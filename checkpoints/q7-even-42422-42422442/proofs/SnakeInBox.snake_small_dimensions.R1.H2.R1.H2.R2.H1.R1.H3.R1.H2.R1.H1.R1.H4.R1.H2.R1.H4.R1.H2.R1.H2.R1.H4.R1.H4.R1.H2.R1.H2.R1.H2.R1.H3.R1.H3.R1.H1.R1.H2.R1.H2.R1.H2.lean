import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s20476 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 810727104206766096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 139646433230934) (lf 1417261) (lf 1417261)) (node (lf 133055068520594) (lf 17181474884) (lf 133055068520594) (lf 133055068520594)) (lf 3457327)) (node (node (lf 2885787659) (lf 864776895999770652) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 16846340214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990891) (lf 140753327489132) (lf 1990891) (lf 1990891)) (lf 3457393)) (node (node (lf 936845489248256140) (lf 1144013269854748712) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1581241) (lf 140754334613612) (lf 1581241) (lf 1581241)) (lf 140203773485231) (lf 98966985670696)) (node (node (lf 105014031999119) (lf 11677630510) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 1153052356020912142) (lf 175926223028280) (lf 175926223028280)) (lf 2089087) (lf 107215269396544))) (node (node (node (lf 872488965) (lf 139647641436176) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 1130534357481406472) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765570287955020955674) (lf 17181884534) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3375425)) (node (node (lf 95118293049477) (lf 819741997224230942) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 1130512369261789222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443580645) (lf 8560226107782356140102) (lf 16443580645) (lf 16443580645)) (lf 3359103)) (node (node (lf 12147925139) (lf 139646433230888) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (lf 7852679219) (lf 107213927022636)) (node (node (lf 88255274414894044227608610) (lf 98961818452020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 614467) (lf 6789140491931134230550) (lf 614467) (lf 614467)) (lf 3162371) (lf 17046683715))) (node (node (node (lf 13221601413) (lf 819740897712603164) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 1130512368053829652) (lf 97318524510375) (lf 97318524510375)) (node (lf 794717) (lf 936845490657034278) (lf 794717) (lf 794717)) (lf 3244363)) (node (node (lf 87420906365063) (lf 810734799177547806) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104703966975552176150) (lf 1130512370469748792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7986798663) (lf 89620666974236)) (node (node (lf 12282159239) (lf 819749696624312364) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 140749300629512) (lf 12953559221) (lf 12953559221)) (lf 65427854778423) (lf 95663283527726)) (node (node (lf 88859811120682653817520134) (lf 12214599734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 114360215797796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3244303) (lf 6715326490739862650896))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 97318524526737) (lf 12349300792) (lf 97318524526737) (lf 97318524526737)) (node (lf 1585320401457348688) (lf 1153051258119880742) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440993)) (node (node (lf 44531361898505) (lf 10603888670) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 1130537660042870852) (lf 1515577) (lf 1515577)) (lf 7315742763) (lf 864780749256523806)) (node (node (lf 1269899) (lf 6715425586424339398702) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 82472901722126) (lf 8523341855) (lf 8523341855)) (lf 2023609) (lf 12215148598)) (node (node (lf 57728185999397) (lf 1144019866924777536) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027382927) (lf 15839133804) (lf 14027382927) (lf 14027382927)) (lf 3178789) (lf 94567664025616)))) (node (node (node (node (lf 1335429) (lf 819734303461523472) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 16845438984) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12544200348022960848916) (lf 17181491270) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3359031)) (node (node (lf 7453250302387237781643) (lf 10469670940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 747687708499165220) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990819) (lf 140753998577782) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 1543675923) (lf 105557948629032) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 6789041405042750504968) (lf 516139) (lf 516139)) (lf 16040911023) (lf 105564055535656)) (node (node (lf 999903581552459918) (lf 95663283666990) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744817) (lf 135249863294996) (lf 141300197744817) (lf 141300197744817)) (lf 1720444884026638398) (lf 13086916680))) (node (node (node (lf 1409392645) (lf 1143993478645809168) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 738675560435449868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2056413) (lf 8707610890496253411364) (lf 2056413) (lf 2056413)) (lf 3506497)) (node (node (lf 774704907479523466) (lf 1144001175226744862) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9002857884217955877012) (lf 1130533259983028262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15906676933) (lf 9076843033735778336848) (lf 15906676933) (lf 15906676933)) (lf 3473791)) (node (node (lf 99516339626117) (lf 783720898799976492) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 1153011673687425032) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2007157) (lf 94564442800163)) (node (node (lf 125906229502117) (lf 139650057355316) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 792724803948953622) (lf 1663171) (lf 1663171)) (lf 3293443) (lf 13087014998))) (node (node (node (lf 1105927) (lf 85768349745180) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 138000521674774) (lf 131404458762415) (lf 131404458762415)) (node (lf 761885) (lf 140749300875302) (lf 761885) (lf 761885)) (lf 3391829)) (node (node (lf 11745239183) (lf 9371756724247253647390) (lf 11745239183) (lf 11745239183)) (node (lf 105015777091751) (lf 1130533261190987832) (lf 105015777091751) (lf 105015777091751)) (lf 16577798375) (lf 878297595318222876)) (node (node (lf 12416376981) (lf 864785692898099244) (lf 12416376981) (lf 12416376981)) (node (lf 12685058205) (lf 1153029265873731592) (lf 12685058205) (lf 12685058205)) (lf 16577880247) (lf 819754099167117364)) (node (node (lf 819750800901554310) (lf 1144014369366638646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 135250937036836) (lf 57729259987013) (lf 57729259987013)) (lf 3490065) (lf 711647912404434960))) (node (node (node (lf 11208417415) (lf 9371729701549977747484) (lf 11208417415) (lf 11208417415)) (node (lf 97318457409680) (lf 16845930564) (lf 97318457409680) (lf 97318457409680)) (node (lf 193520556818512) (lf 1062950678941237304) (lf 193520556818512) (lf 193520556818512)) (lf 3539297)) (node (node (lf 1225023080250851336) (lf 86867190644766) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953542185) (lf 1130533262130511942) (lf 35737953542185) (lf 35737953542185)) (lf 893035) (lf 10603749406)) (node (node (lf 10478164998020038606868) (lf 810743596881182766) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 11812323342) (lf 17114341567) (lf 17114341567)) (lf 2007225) (lf 100062001020963)) (node (node (lf 10920940896786378440712) (lf 786504) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 999913480043151502) (lf 107764488110136) (lf 999913480043151502) (lf 999913480043151502)) (lf 3211559) (lf 6641611572038928285712)))) (node (node (node (node (lf 1597575) (lf 864770299735310352) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 138000521560072) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 17181573200) (lf 65426780905495) (lf 65426780905495)) (lf 3211577)) (node (node (lf 24740957921293) (lf 85767679016988) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864341) (lf 1071946881670430756) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047258149) (lf 8707908139066776682552) (lf 7047258149) (lf 7047258149)) (lf 3219847)) (node (node (lf 1220629) (lf 589864) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 91268592222216) (lf 1564861) (lf 1564861)) (lf 7449976913) (lf 6442778659)) (node (node (lf 352291) (lf 1144009971320143918) (lf 352291) (lf 352291)) (node (lf 869299194305118384) (lf 90170020102166) (lf 869299194305118384) (lf 869299194305118384)) (lf 140204310388927) (lf 688195))) (node (node (node (lf 4630683653) (lf 6641539521041959993372) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 10403037198) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826971) (lf 1098975077108449316) (lf 1826971) (lf 1826971)) (lf 3195205)) (node (node (lf 17043571204103) (lf 94568603549726) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424767508519) (lf 140754334040102) (lf 65424767508519) (lf 65424767508519)) (node (lf 15369543845) (lf 1153056760509939822) (lf 15369543845) (lf 15369543845)) (lf 10939924496)) (node (node (lf 47830836371463) (lf 98967589650476) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575901) (lf 8560036922513145774088) (lf 4362575901) (lf 4362575901)) (lf 13724904574675183108148) (lf 819750800632234030)) (node (node (lf 1026919682161262724) (lf 105565330604086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940565910645915652) (lf 1107982275423682582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 3449251) (lf 5829873768000938803216))) (node (node (node (lf 1543626759) (lf 7084324429206577840156) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 1130531059885998102) (lf 131403384938639) (lf 131403384938639)) (node (lf 8523620447) (lf 1153022670817132582) (lf 8523620447) (lf 8523620447)) (lf 3424599)) (node (node (lf 96217938911367) (lf 9371765731446508404766) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 140754334187576) (lf 135801968418967) (lf 135801968418967)) (lf 16040911015) (lf 85767678615580)) (node (node (lf 1220745) (lf 11543429164) (lf 1220745) (lf 1220745)) (node (lf 4362592303) (lf 8707908112678497615880) (lf 4362592303) (lf 4362592303)) (lf 1144050111280365750) (lf 12080144436)) (node (node (lf 8486322024707295297670) (lf 12885491776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 127554489745446) (lf 57729796874309) (lf 57729796874309)) (lf 3391773) (lf 819734300642836496))) (node (node (node (lf 40134926016521) (lf 810733701276532764) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 16846225512) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 1044942877501489220) (lf 1892581) (lf 1892581)) (lf 3309923)) (node (node (lf 97316511015049) (lf 1144001175227121694) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639157) (lf 140754334302278) (lf 12416639157) (lf 12416639157)) (lf 130307833233580) (lf 89620801650718)) (node (node (lf 990895282651873428) (lf 819750795464851502) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 6125057700878335901710) (lf 12819226783) (lf 12819226783)) (lf 1908921) (lf 1144014371850010678)) (node (node (lf 7181033515) (lf 786516) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770662473870) (lf 129754720993336) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3162411) (lf 783705505637187600)))) (node (node (node (node (lf 1335443) (lf 1143993478645612560) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1130517864806744072) (lf 97318390243469) (lf 97318390243469)) (node (lf 778333) (lf 17181802604) (lf 778333) (lf 778333)) (lf 3473723)) (node (node (lf 95118293049483) (lf 1144000075715493916) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 138000521805862) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852564549) (lf 1153030369411907652) (lf 7852564549) (lf 7852564549)) (lf 3441021)) (node (node (lf 46731190509573) (lf 17046683688) (lf 46731190509573) (lf 46731190509573)) (node (lf 2056381) (lf 108860778528776) (lf 2056381) (lf 2056381)) (lf 202317522370640) (lf 783720904101576748)) (node (node (lf 1400995) (lf 9371765743541136310324) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119024) (lf 130851950936086) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9445881521099197104318) (lf 1335392))) (node (node (node (lf 11074084997) (lf 86871887822876) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 140754333843470) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663131) (lf 1153022670682914852) (lf 1663131) (lf 1663131)) (lf 3211591)) (node (node (lf 9961448974183116652550) (lf 95668115193886) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 138004279984232) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 79171279937552)) (node (node (lf 10671546515) (lf 9371756731943835041836) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 882802293115224072) (lf 499765) (lf 499765)) (lf 2023543) (lf 11677491246)) (node (node (lf 56628540203047) (lf 100061330079798) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357547602052) (lf 11812503588) (lf 125357547602052) (lf 125357547602052)) (lf 3178761) (lf 702640712344371216))) (node (node (node (lf 4764917767) (lf 774704904257503260) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 11141341222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8523603999) (lf 9002947947960004640806) (lf 8523603999) (lf 8523603999)) (lf 3440987)) (node (node (lf 6420178585566483398790) (lf 9371810767442782191646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925158) (lf 1130517868833275972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047028777) (lf 774708756708950046)) (node (node (lf 253979) (lf 94564443127852) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 127552744914956) (lf 4228309023) (lf 4228309023)) (lf 17249001705) (lf 107214464090164)) (node (node (lf 31338833174537) (lf 12885688384) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 12349472824) (lf 1663051) (lf 1663051)) (lf 3359007) (lf 6420241635954756255760))) (node (node (node (lf 9731907719) (lf 819740899725983772) (lf 9731907719) (lf 9731907719)) (node (lf 12148170899) (lf 16846274670) (lf 12148170899) (lf 12148170899)) (node (lf 1925351) (lf 140751448440912) (lf 1925351) (lf 1925351)) (lf 3309929)) (node (node (lf 114910844559501) (lf 94564442800168) (lf 114910844559501) (lf 114910844559501)) (node (lf 1515703) (lf 140754334384208) (lf 1515703) (lf 1515703)) (lf 8523735147) (lf 107213926793256)) (node (node (lf 10551816850382935736334) (lf 864786792409727022) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 828759097989333006) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 208914994790460) (lf 12885450816)) (node (node (lf 15772000427) (lf 17046683744) (lf 15772000427) (lf 15772000427)) (node (lf 6510223377) (lf 108864805060676) (lf 6510223377) (lf 6510223377)) (lf 3391789) (lf 7084360451406527102992))))) (node (node (node (node (node (lf 1106053) (lf 9371756716550672252944) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 1130481580922486792) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 114362497499206) (lf 64327135158293) (lf 64327135158293)) (lf 3506479)) (node (node (lf 5033287691) (lf 864776896133988380) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 2097179) (lf 1482805) (lf 1482805)) (node (lf 1925315) (lf 1099009162774216814) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 936845489248256136) (lf 864791188308672552) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 516157) (lf 140754334629998) (lf 516157) (lf 516157)) (lf 16040943791) (lf 98960543219752)) (node (node (lf 855771350710796430) (lf 11677646894) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011896) (lf 90169885884436) (lf 175926223011896) (lf 175926223011896)) (lf 1720444884563640414) (lf 1144019869408149568))) (node (node (node (lf 1409359877) (lf 79171280338960) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1130537656016338952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827037) (lf 792724804888477732) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 6346382602072256233604) (lf 864777994169024542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424759972) (lf 1130517866820010022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15638241477) (lf 9076734941847163109446) (lf 15638241477) (lf 15638241477)) (lf 3383707)) (node (node (lf 10537312389) (lf 6641611587432091074604) (lf 10537312389) (lf 10537312389)) (node (lf 1466523) (lf 6789140484234552836104) (lf 1466523) (lf 1466523)) (lf 7986896947) (lf 11544059948)) (node (node (lf 88255274378863047984037892) (lf 98962489540660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 7231862349700968775702) (lf 680003) (lf 680003)) (lf 3187075) (lf 17047249022))) (node (node (node (lf 11074183301) (lf 864776894657396764) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155303) (lf 1130517865612050452) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510321693) (lf 1044931881714122790) (lf 6510321693) (lf 6510321693)) (lf 3293515)) (node (node (lf 9731956871) (lf 98966650126366) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1130517868027969592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7986798631) (lf 107212853018652)) (node (node (lf 100615985488007) (lf 9371765739143089799212) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 8560117987306438590472) (lf 12953559213) (lf 12953559213)) (lf 13798732086116386390102) (lf 95668451147822)) (node (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 127554355527716) (lf 15503777927) (lf 15503777927)) (lf 3293455) (lf 7084261372214724771856))) (node (node (node (lf 13355786375) (lf 783712102706954268) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783057) (lf 16845832248) (lf 106114751783057) (lf 106114751783057)) (node (lf 1585320401457348688) (lf 1153052357631524902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473761)) (node (node (lf 44531361882121) (lf 10603905054) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 140754334285892) (lf 35737953558581) (lf 35737953558581)) (lf 16040960235) (lf 878307491057238046)) (node (node (lf 1286173) (lf 7084360467899201519662) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 6051207674188580175886) (lf 12953575607) (lf 12953575607)) (lf 17248985321) (lf 100066497560630)) (node (node (lf 57727112224777) (lf 1144019866924793920) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730767) (lf 15973351534) (lf 16040730767) (lf 16040730767)) (lf 3195173) (lf 774698306382430224)))) (node (node (node (node (lf 1597573) (lf 9371765723749927010320) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 738675560167014408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262509879316) (lf 127557308317776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424567)) (node (node (lf 1155085) (lf 10469687324) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 828752501791981604) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929278100447367282850) (lf 7674737348549831868472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277175)) (node (node (lf 3422740499) (lf 105558753935400) (lf 3422740499) (lf 3422740499)) (node (lf 516123) (lf 9076437670186895654920) (lf 516123) (lf 516123)) (lf 17114718383) (lf 1335336)) (node (node (lf 8191210140077751713934) (lf 95663954755630) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 7674593213570546450452) (lf 141300197728441) (lf 141300197728441)) (lf 14093884494345342271550) (lf 13086933064))) (node (node (node (lf 2483134469) (lf 711654505716105244) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 882790748511567884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827027) (lf 1153012775078117412) (lf 1827027) (lf 1827027)) (lf 3522881)) (node (node (lf 774704907278172292) (lf 6715389548831227346974) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 1071947981182058534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15906676901) (lf 1153049061915164752) (lf 15906676901) (lf 15906676901)) (lf 3506559)) (node (node (lf 1237015) (lf 783720899605282860) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 792724803009429512) (lf 1548349) (lf 1548349)) (lf 7852679221) (lf 94568939520044)) (node (node (lf 810742502000967812) (lf 98962489638964) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 7674593214670058078230) (lf 1728707) (lf 1728707)) (lf 3318163) (lf 139646433230883))) (node (node (node (lf 1006706695) (lf 6420241642551826022428) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 1130511268676403222) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810588) (lf 7674674288259443916838) (lf 1810588) (lf 1810588)) (lf 3424597)) (node (node (lf 96217938911371) (lf 7084369466302363254814) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 1071957876786708536) (lf 135802102669479) (lf 135802102669479)) (lf 15638257863) (lf 10940022812)) (node (node (lf 12416376969) (lf 9371810775139363586092) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 7674737322161552801800) (lf 12684992669) (lf 12684992669)) (lf 17114783975) (lf 819754092724666420)) (node (node (lf 1035927981531652258) (lf 100062001283126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 17181212708) (lf 40136939708425) (lf 40136939708425)) (lf 3277077) (lf 9371657637358869921808))) (node (node (node (lf 13355901063) (lf 7084360458003596869660) (lf 13355901063) (lf 13355901063)) (node (lf 864788446912544912) (lf 16845946950) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556802128) (lf 1107986675215024184) (lf 193520556802128) (lf 193520556802128)) (lf 3162467)) (node (node (lf 1225023080250834952) (lf 86867861733406) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11511056563710617616424) (lf 1130534361642156102) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 893029) (lf 13087522846)) (node (node (lf 10478164998020038606860) (lf 9371756733043346669614) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 101164599672846) (lf 12819292335) (lf 12819292335)) (lf 2105577) (lf 100066497658934)) (node (node (lf 1400875) (lf 17046683720) (lf 1400875) (lf 1400875)) (node (lf 1071971074081079438) (lf 108863999754296) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 3260711) (lf 6715398548333900709904)))) (node (node (node (node (lf 1204363) (lf 9371810759746200797200) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 828747552714588168) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672326) (lf 135255500439656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277113)) (node (node (lf 9887652990688889487364) (lf 85768350105628) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987297813) (lf 1130534359360454692) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852630117) (lf 1153051259327840312) (lf 7852630117) (lf 7852630117)) (lf 3375485)) (node (node (lf 29139004465171) (lf 6443040808) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548467) (lf 11812274184) (lf 1548467) (lf 1548467)) (lf 7449944145) (lf 13087014952)) (node (node (lf 417827) (lf 1144009971320225838) (lf 417827) (lf 417827)) (node (lf 9445602264933595545776) (lf 91269531746326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9445881521099734106334) (lf 704547))) (node (node (node (lf 4630814725) (lf 6715326497336932417564) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 16845488142) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728715) (lf 140749300858916) (lf 1728715) (lf 1728715)) (lf 3260741)) (node (node (lf 25840603766799) (lf 774706002963824670) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 138001058758712) (lf 65424767508503) (lf 65424767508503)) (lf 7449944167) (lf 9664225296)) (node (node (lf 47832447049751) (lf 810742496564248620) (lf 47832447049751) (lf 47832447049751)) (node (lf 532541) (lf 8707610875103090622472) (lf 532541) (lf 532541)) (lf 16443662517) (lf 864786796906020910)) (node (node (lf 1368103) (lf 864791189650931766) (lf 1368103) (lf 1368103)) (node (lf 15302435010) (lf 140749300744214) (lf 15302435010) (lf 15302435010)) (lf 3482023) (lf 6420169578360718196752))) (node (node (node (lf 2617368583) (lf 774704902646890524) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 140754333909014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510338079) (lf 7674728331454972461094) (lf 6510338079) (lf 6510338079)) (lf 3490135)) (node (node (lf 10671480967) (lf 105563719991326) (lf 10671480967) (lf 10671480967)) (node (lf 105015642742935) (lf 891820483057057819) (lf 105015642742935) (lf 105015642742935)) (lf 16577781959) (lf 1144021518205829148)) (node (node (lf 1515657) (lf 11543511084) (lf 1515657) (lf 1515657)) (node (lf 4362592287) (lf 1153049057083326472) (lf 4362592287) (lf 4362592287)) (lf 17249001717) (lf 98962489376803)) (node (node (lf 31338833174565) (lf 105559559307328) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 130853024677926) (lf 57729259970569) (lf 57729259970569)) (lf 3473693) (lf 864770297587630096))) (node (node (node (lf 9740205138888510980100) (lf 9371756723147742019612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 15838961772) (lf 3691421747) (lf 3691421747)) (node (lf 1925349) (lf 140750643134532) (lf 1925349) (lf 1925349)) (lf 3342691)) (node (node (lf 114910844559503) (lf 1144001175227203614) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 1130531063778312272) (lf 12416639157) (lf 12416639157)) (lf 15906717868) (lf 1144003926154002462)) (node (node (lf 990895282651873420) (lf 819750796135940142) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 6789140487533087719438) (lf 17114325167) (lf 17114325167)) (lf 2089211) (lf 107215269199936)) (node (node (lf 90068884478223274941366282) (lf 17046683732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 130854232637496) (lf 1712209) (lf 1712209)) (lf 3309867) (lf 783705506442493968)))) (node (node (node (node (lf 1597587) (lf 9664364560) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1044920334828765192) (lf 130304007577765) (lf 130304007577765)) (node (lf 761883) (lf 135255903092846) (lf 761883) (lf 761883)) (lf 3506491)) (node (node (lf 86321394720901) (lf 1144000075715575836) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517816152213) (lf 828753601303609382) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852564517) (lf 8560226106682844512324) (lf 7852564517) (lf 7852564517)) (lf 3473789)) (node (node (lf 46732801187861) (lf 139646433132584) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 127552476479496) (lf 1564851) (lf 1564851)) (lf 202317522337872) (lf 810742494416699427)) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 1153027620096901296) (lf 135249997512726) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 9408965512754617893054) (lf 786499))) (node (node (node (lf 13221568645) (lf 711654508803112988) (lf 13221568645) (lf 13221568645)) (node (lf 11142328842320922066958) (lf 10403086356) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9224371956932425629850) (lf 8707908128071660404772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260743)) (node (node (lf 9961448981879698046982) (lf 783713202218582046) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93694038668630720082395158) (lf 138004548419692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7986864231) (lf 89619862126608)) (node (node (lf 12282159251) (lf 7084369473998944649260) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 891809492369981448) (lf 4094009373) (lf 4094009373)) (lf 69826975260759) (lf 13087653934)) (node (node (lf 56628003266567) (lf 100062001168438) (lf 56628003266567) (lf 56628003266567)) (node (lf 125357547602052) (lf 101166076067876) (lf 125357547602052) (lf 125357547602052)) (lf 3211529) (lf 702640713149677584))) (node (node (node (lf 4765048839) (lf 9371720694350722990108) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 16845684774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2089183) (lf 9076734924254977064998) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 1187857) (lf 10603790366) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1130531062973005892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13282128667113555558440) (lf 783715955963707422)) (node (node (lf 1286299) (lf 1144008871808499756) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 135249326424076) (lf 8523341879) (lf 8523341879)) (lf 2105591) (lf 1144013272338382900)) (node (node (lf 57728185999399) (lf 139650862661696) (lf 57728185999399) (lf 57728185999399)) (node (lf 1486246156182241290) (lf 13154779204) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 3408159) (lf 6641602564839673528336))) (node (node (node (lf 9731907717) (lf 819740899860201500) (lf 9731907717) (lf 9731907717)) (node (lf 16308936883) (lf 16375832692) (lf 16308936883) (lf 16308936883)) (node (lf 1990887) (lf 140753059053672) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 114910844559497) (lf 95663954444328) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953526453) (lf 1130533264412213352) (lf 12953526453) (lf 12953526453)) (lf 7449927727) (lf 95668450738216)) (node (node (lf 10551960982613777399830) (lf 11677532206) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 1044931880103510030) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 208914994659388) (lf 13087801408)) (node (node (lf 11745452171) (lf 6443155540) (lf 11745452171) (lf 11745452171)) (node (lf 1712272) (lf 114362363281476) (lf 1712272) (lf 1712272)) (lf 3457325) (lf 810727102596153360))))) (node (node (node (node (node (lf 1138821) (lf 7084369458605781860368) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1130485978969063432) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 127556637229126) (lf 64327135043605) (lf 64327135043605)) (lf 3277107)) (node (node (lf 9597722763) (lf 864776896805077020) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 2097307) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925283) (lf 1108016362028974190) (lf 1925283) (lf 1925283)) (lf 3309941)) (node (node (lf 936845489248239752) (lf 100060390408232) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 499755) (lf 5534662808028219293704) (lf 499755) (lf 499755)) (lf 17114718439) (lf 100066497314856)) (node (node (lf 999886538786652302) (lf 11677728814) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691389105) (lf 114359142055956) (lf 106115691389105) (lf 106115691389105)) (lf 1720444884563640382) (lf 589859))) (node (node (node (lf 2483101701) (lf 1143993478645710864) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1130538755527983112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1810643) (lf 6789149506826970382372) (lf 1810643) (lf 1810643)) (lf 3440961)) (node (node (lf 702640716170477700) (lf 86867190284318) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002857885867424759956) (lf 1044926383417786406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638241445) (lf 1153035867104346182) (lf 15638241445) (lf 15638241445)) (lf 3408255)) (node (node (lf 12147990677) (lf 6715398563727063498796) (lf 12147990677) (lf 12147990677)) (node (lf 2056371) (lf 8560027915313891016712) (lf 2056371) (lf 2056371)) (lf 7718199347) (lf 13087637548)) (node (node (lf 88255274414891845003001860) (lf 12080300084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8560027923010472411158) (lf 1614019) (lf 1614019)) (lf 3227907) (lf 6443139139))) (node (node (node (lf 13221666949) (lf 10469310492) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 16845553686) (lf 97318524477583) (lf 97318524477583)) (node (lf 761941) (lf 1062946280223637542) (lf 761941) (lf 761941)) (lf 3342667)) (node (node (lf 96217938927759) (lf 810734800117071902) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730988573316399126) (lf 1044936279022436408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6912794663) (lf 774708756574732316)) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 8707691939896383438856) (lf 12953559197) (lf 12953559197)) (lf 13798732086116386390070) (lf 107214061436974)) (node (node (lf 100617059360903) (lf 100061330178102) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 129753378816036) (lf 126457193447558) (lf 126457193447558)) (lf 3408145) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 783712102841171996) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766673) (lf 13153894427) (lf 106114751766673) (lf 106114751766673)) (node (lf 193520556818524) (lf 936849889374634040) (lf 193520556818524) (lf 193520556818524)) (lf 3490145)) (node (node (lf 1224988445433233416) (lf 10603986974) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 1130517868967493702) (lf 31339772813353) (lf 31339772813353)) (lf 16040943787) (lf 107212987498526)) (node (node (lf 10478020865789331144716) (lf 98967723868206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 90169483231246) (lf 12953575599) (lf 12953575599)) (lf 2105589) (lf 100061195821110)) (node (node (lf 57728185999369) (lf 1144019866924875840) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040648847) (lf 16510222454) (lf 16040648847) (lf 16040648847)) (lf 3309861) (lf 774698307187736592)))) (node (node (node (node (lf 1138823) (lf 105562780467216) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 747682759421771784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426781003799) (lf 129756331606096) (lf 65426781003799) (lf 65426781003799)) (lf 3473719)) (node (node (lf 15944059559947) (lf 10469769244) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638464533) (lf 1044925283906158628) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852597349) (lf 8560226100085774745656) (lf 7852597349) (lf 7852597349)) (lf 3449251)) (node (node (lf 12013723795) (lf 105559559241768) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 1152999579059339272) (lf 417835) (lf 417835)) (lf 1144045712696983726) (lf 1597480)) (node (node (lf 303139) (lf 1144009971320127534) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 1062946279015677972) (lf 141300197728433) (lf 141300197728433)) (lf 141304358953151) (lf 6443040803))) (node (node (node (lf 4630618117) (lf 6346391615862070296604) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1130531059214909452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827019) (lf 828759099465728036) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 774704907479523460) (lf 7084324430306089467934) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 1130534359494672422) (lf 1499191) (lf 1499191)) (node (lf 16443547845) (lf 1153056758496673872) (lf 16443547845) (lf 16443547845)) (lf 3539327)) (node (node (lf 47830836371475) (lf 9371729710346070769708) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 6789149491433807593480) (lf 4362575925) (lf 4362575925)) (lf 7852564533) (lf 1144008874291871788)) (node (node (lf 1026919682631049378) (lf 98962489655348) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940559313576148996) (lf 828759098526203926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3326211) (lf 139648916504672))) (node (node (node (lf 2617319431) (lf 6641602571436743295004) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 1130512368188047382) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826911) (lf 8560118003799113007142) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 10671480971) (lf 100066161770526) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669463) (lf 1130534360702631992) (lf 135802102669463) (lf 135802102669463)) (lf 15638257831) (lf 10469531676)) (node (node (lf 1237129) (lf 94564443029548) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 1153030365385375752) (lf 1564735) (lf 1564735)) (lf 17114783927) (lf 864790095440904244)) (node (node (lf 1035923583015338118) (lf 1144014369366655030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 11812519974) (lf 57729796874311) (lf 57729796874311)) (lf 3277079) (lf 783705503087001616))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (node (lf 105564995960976) (lf 16846028880) (lf 105564995960976) (lf 105564995960976)) (node (lf 942181) (lf 140749837828152) (lf 942181) (lf 942181)) (lf 3195235)) (node (node (lf 79724190736521) (lf 1144001175227105310) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405154423445291048) (lf 1130537660177088582) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 892973) (lf 86867056287774)) (node (node (lf 846763051944411276) (lf 100067235512366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 135249460641806) (lf 12819292319) (lf 12819292319)) (lf 17248886969) (lf 100062001127478)) (node (node (lf 3154485291) (lf 6443155528) (lf 3154485291) (lf 3154485291)) (node (lf 1071978771065159822) (lf 114361557975096) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3326247) (lf 7084333429808762830864)))) (node (node (node (node (lf 1335435) (lf 9664266256) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1130504670667014152) (lf 95119232770189) (lf 95119232770189)) (node (lf 12617996332616565440534) (lf 17181769832) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3359035)) (node (node (lf 86321394720907) (lf 1144000075715477532) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337380) (lf 1130537657895387172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7315693637) (lf 1153052358839484472) (lf 7315693637) (lf 7315693637)) (lf 3391869)) (node (node (lf 46731190509587) (lf 139646433034280) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548459) (lf 101164197019656) (lf 1548459) (lf 1548459)) (lf 7315726417) (lf 139648916504616)) (node (node (lf 1351843) (lf 7084369478396991160372) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 114359276273686) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9445881521099734106302) (lf 1335382))) (node (node (node (lf 9463472261) (lf 7084261378811794538524) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 1130511268139532302) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056403) (lf 8560118002699601379364) (lf 2056403) (lf 2056403)) (lf 3293509)) (node (node (lf 25840603750411) (lf 774706003098042398) (lf 25840603750411) (lf 25840603750411)) (node (lf 30239992635415) (lf 138001864065092) (lf 30239992635415) (lf 30239992635415)) (lf 7986815079) (lf 13087408144)) (node (node (lf 47832446984199) (lf 810742496698466348) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094074925) (lf 1153012773199069192) (lf 4094074925) (lf 4094074925)) (lf 16443547829) (lf 107214061240366)) (node (node (lf 30239724216359) (lf 864791190456238134) (lf 30239724216359) (lf 30239724216359)) (node (lf 13222035588) (lf 1153022669743390742) (lf 13222035588) (lf 13222035588)) (lf 3514795) (lf 6641530507245635469328))) (node (node (node (lf 4764852231) (lf 94568469331996) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 11007123492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8523604055) (lf 7674737338654227218470) (lf 8523604055) (lf 8523604055)) (lf 3359067)) (node (node (lf 11745222791) (lf 864777995645616158) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 1130512371275055172) (lf 135801968320663) (lf 135801968320663)) (lf 16577781927) (lf 89620801191966)) (node (node (lf 101165137297544) (lf 139649520484396) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523358271) (lf 90169349013516) (lf 8523358271) (lf 8523358271)) (lf 16577896681) (lf 98966986031156)) (node (node (lf 22542605918217) (lf 12885590080) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 135251071254566) (lf 57729796874249) (lf 57729796874249)) (lf 3490077) (lf 79170474672144))) (node (node (node (lf 79791760605864921497911300) (lf 7084369465202851627036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 16846258284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1876163) (lf 1044943977013116998) (lf 1876163) (lf 1876163)) (lf 3178857)) (node (node (lf 97316510998665) (lf 864785690750451752) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953526455) (lf 1130537660848177232) (lf 12953526455) (lf 12953526455)) (lf 15906668716) (lf 1144021518340046878)) (node (node (lf 8117414155484147122316) (lf 105564793733166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 8560027918612425900046) (lf 17114325151) (lf 17114325151)) (lf 2056435) (lf 12885426211)) (node (node (lf 11745468587) (lf 786518) (lf 11745468587) (lf 11745468587)) (node (lf 6510223433) (lf 135252279214136) (lf 6510223433) (lf 6510223433)) (lf 3326251) (lf 9371729694952907980816)))) (node (node (node (node (lf 7158066364012550996100) (lf 9664380944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 1130531058946473992) (lf 103915728511117) (lf 103915728511117)) (node (lf 778323) (lf 17181818990) (lf 778323) (lf 778323)) (lf 3522875)) (node (node (lf 95117487743109) (lf 774706000279437342) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447589) (lf 1130504672680280102) (lf 103916265447589) (lf 103916265447589)) (node (lf 6778560549) (lf 1153035866970128452) (lf 6778560549) (lf 6778560549)) (lf 3506557)) (node (node (lf 10182981059645083369476) (lf 6443155496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 135249057988616) (lf 1564843) (lf 1564843)) (lf 202317388120144) (lf 810742501865848876)) (node (node (lf 1351717) (lf 864790090944610356) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 17181098006) (lf 565315) (lf 565315)) (lf 17249067201) (lf 1597536))) (node (node (node (lf 10000375941) (lf 711654509474201628) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 16845537300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 1153051257985663012) (lf 1810525) (lf 1810525)) (lf 3342663)) (node (node (lf 87420906365067) (lf 783713202352799774) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855654) (lf 17181925552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449927751) (lf 107212048171024)) (node (node (lf 10671546503) (lf 100067101294636) (lf 10671546503) (lf 10671546503)) (node (lf 499757) (lf 1044931879700856840) (lf 499757) (lf 499757)) (lf 69826975162455) (lf 95668451049518)) (node (node (lf 88859811120685952419553314) (lf 12214501430) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 107763145932836) (lf 1630279) (lf 1630279)) (lf 3293449) (lf 6346391609265000529936))) (node (node (node (lf 9597689991) (lf 6641611578635998052380) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 1441947) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826975) (lf 1153035864956862502) (lf 1826975) (lf 1826975)) (lf 3375457)) (node (node (lf 9346855575561) (lf 86867056328734) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 1130533261996294212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638249700) (lf 810734798842003486)) (node (node (lf 1302683) (lf 94564443144236) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 17181016076) (lf 4228243487) (lf 4228243487)) (lf 2023657) (lf 864791194952532022)) (node (node (lf 57727112241161) (lf 105558888316992) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 13288996934) (lf 1663115) (lf 1663115)) (lf 3440927) (lf 6715389541134645952528))) (node (node (node (lf 79174032212100) (lf 819740900531290140) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388627) (lf 16846323828) (lf 12282388627) (lf 12282388627)) (node (lf 1892547) (lf 1071986465498316908) (lf 1892547) (lf 1892547)) (lf 3375473)) (node (node (lf 792713258540826760) (lf 864790088797028392) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953526453) (lf 1130534363923857512) (lf 12953526453) (lf 12953526453)) (lf 8523735087) (lf 107214061027368)) (node (node (lf 10551960982613777399822) (lf 95663954657326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 1153022669206519822) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 208914457788476) (lf 105564055715904)) (node (node (lf 15772016811) (lf 139646433149012) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 127556503011396) (lf 5839167571) (lf 5839167571)) (lf 3359023) (lf 98965710602256))))) (node (node (node (node (node (lf 1204357) (lf 819734302656217104) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 10402988040) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308438262509879364) (lf 135253218738246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3424565)) (node (node (lf 11476787339) (lf 85768350007324) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 2097403) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990851) (lf 140753461706862) (lf 1990851) (lf 1990851)) (lf 3211639)) (node (node (lf 1204243) (lf 100062001020968) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 792711608869699592) (lf 516147) (lf 516147)) (lf 140203773452463) (lf 107214597963816)) (node (node (lf 999903581552459926) (lf 139649654702126) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 127553281785876) (lf 141300197744825) (lf 141300197744825)) (lf 1720444884563509310) (lf 1597512))) (node (node (node (lf 4630585349) (lf 79171280355344) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 140754333794312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 774698310208405636) (lf 86867861372958) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002839869819446395028) (lf 1130531060959739942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443613413) (lf 1153049061244076102) (lf 16443613413) (lf 16443613413)) (lf 3441023)) (node (node (lf 12147925125) (lf 95669054717996) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 8707601867903835865096) (lf 2056363) (lf 2056363)) (lf 16577880243) (lf 94563771899948)) (node (node (lf 99517413499013) (lf 12080382004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9076536757075279380502) (lf 1630403) (lf 1630403)) (lf 3260675) (lf 139646433132611))) (node (node (node (lf 13221798021) (lf 85767544438812) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 1130494776001740822) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820701) (lf 1107982276497424422) (lf 6241820701) (lf 6241820701)) (lf 3375445)) (node (node (lf 10671497359) (lf 810734800788160542) (lf 10671497359) (lf 10671497359)) (node (lf 101717107957927) (lf 1130531062167699512) (lf 101717107957927) (lf 101717107957927)) (lf 16040927463) (lf 878296495806578716)) (node (node (lf 10134659209) (lf 864785692092792876) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 7674728314962298044424) (lf 12685058221) (lf 12685058221)) (lf 17114783987) (lf 1144009973803499566)) (node (node (lf 127005875364007) (lf 100062001266742) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 134151425392676) (lf 44535120453701) (lf 44535120453701)) (lf 3457297) (lf 711647911599128592))) (node (node (node (lf 11208351879) (lf 783712103512260636) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 13154607172) (lf 105564995961004) (lf 105564995961004)) (node (lf 1585320401457348688) (lf 1044936280431722552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 1225023080250851340) (lf 139648580960286) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558569) (lf 1130531063107223622) (lf 35737953558569) (lf 35737953558569)) (lf 1941613) (lf 10940039198)) (node (node (lf 10478164980977407000588) (lf 810743596210094126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 91268994875406) (lf 12953575583) (lf 12953575583)) (lf 2007273) (lf 100066497577014)) (node (node (lf 10920724715757726105608) (lf 688200) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1071978771065159878) (lf 2097328) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3162407) (lf 9371720687753653223440)))) (node (node (node (node (lf 1335431) (lf 864770298930003984) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856010252) (lf 1130494775062216712) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 65427317907479) (lf 135253889826896) (lf 65427317907479) (lf 65427317907479)) (lf 3178809)) (node (node (lf 15944059559941) (lf 139648446742556) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864357) (lf 1130533259848810532) (lf 64325255864357) (lf 64325255864357)) (node (lf 7047258181) (lf 1153035866164822072) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1144019866924613672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455200006170) (lf 90169080578056) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7449976937) (lf 13086933032)) (node (node (lf 319523) (lf 95663954772014) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 1153051256911921172) (lf 141300197695665) (lf 141300197695665)) (lf 141304358887615) (lf 139651063988296))) (node (node (node (lf 2483200005) (lf 6420178592157042720796) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 140754333827084) (lf 1433647) (lf 1433647)) (node (lf 2056415) (lf 1044931881579905060) (lf 2056415) (lf 2056415)) (lf 3178821)) (node (node (lf 1171471) (lf 774706002158518302) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1130538757541249062) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443547813) (lf 1153055660864077932) (lf 16443547813) (lf 16443547813)) (lf 774698303698001936)) (node (node (lf 30238650327047) (lf 7084360466799689891884) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575917) (lf 7674593206973476683784) (lf 4362575917) (lf 4362575917)) (lf 7852433461) (lf 810743601377476654)) (node (node (lf 1026915284114751620) (lf 1144013269855109172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1071953478404653078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3416479) (lf 139651063988320))) (node (node (node (lf 4764803079) (lf 6715389547731715719196) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 1130517865746268182) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510338135) (lf 8707691956389057855526) (lf 6510338135) (lf 6510338135)) (lf 3408215)) (node (node (lf 11745222795) (lf 819742000042917918) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1130538758749208632) (lf 100617327796375) (lf 100617327796375)) (lf 16040911047) (lf 13087506460)) (node (node (lf 1515671) (lf 11543412780) (lf 1515671) (lf 1515671)) (node (lf 4362592311) (lf 8560226073697495678984) (lf 4362592311) (lf 4362592311)) (lf 16577781943) (lf 12080930868)) (node (node (lf 1035927981061849222) (lf 1144014369366736950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 101166210285606) (lf 57729259986953) (lf 57729259986953)) (lf 3375389) (lf 810727101253877776))) (node (node (node (lf 1122313) (lf 810733700605444124) (lf 1122313) (lf 1122313)) (node (lf 105564995944592) (lf 15570526312) (lf 105564995944592) (lf 105564995944592)) (node (lf 106994141370981130044981282) (lf 891820490170613828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3228003)) (node (node (lf 97316511015053) (lf 86867861749790) (lf 97316511015053) (lf 97316511015053)) (node (lf 106115288719541) (lf 1130538759688732742) (lf 106115288719541) (lf 106115288719541)) (lf 15906717924) (lf 86867190505502)) (node (node (lf 990878240020267148) (lf 819750795330633774) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325175) (lf 17181032462) (lf 17114325175) (lf 17114325175)) (lf 2105529) (lf 107214598307894)) (node (node (lf 7181017131) (lf 139646433230920) (lf 7181017131) (lf 7181017131)) (node (lf 1071978771065127054) (lf 127555697705016) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3457321) (lf 95667175669776)))) (node (node (node (node (lf 1597579) (lf 79171280240656) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1130512367248523272) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104422856248672278) (lf 135255768875116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391803)) (node (node (lf 95117487743115) (lf 85768350122012) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 140754334023716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7315693605) (lf 7674737355146901635140) (lf 7315693605) (lf 7315693605)) (lf 3416479)) (node (node (lf 29139004465157) (lf 786472) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548443) (lf 107761266884616) (lf 1548443) (lf 1548443)) (lf 202317522370664) (lf 139651063988264)) (node (node (lf 1368227) (lf 819754094670823476) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 127553416003606) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 9445881521099733975230) (lf 704579))) (node (node (node (lf 10000343173) (lf 711654507863588892) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 1130512367651176462) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2056395) (lf 8707691955289546227748) (lf 2056395) (lf 2056395)) (lf 3162439)) (node (node (lf 25840603750407) (lf 774706003769131038) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258023) (lf 138001998282822) (lf 65424633258023) (lf 65424633258023)) (lf 7047274567) (lf 79170609111056)) (node (node (lf 10256777044238822162438) (lf 810742497369554988) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 828759097586679816) (lf 4094074909) (lf 4094074909)) (lf 134706416615604) (lf 11678277678)) (node (node (lf 30239724199943) (lf 9371810780636921724982) (lf 30239724199943) (lf 30239724199943)) (node (lf 125357547602052) (lf 91270471270436) (lf 125357547602052) (lf 125357547602052)) (lf 3547567) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 774704903452196892) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 16845668388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6376054815) (lf 8560226090190170095654) (lf 6376054815) (lf 6376054815)) (lf 3391835)) (node (node (lf 11745353871) (lf 864777996316704798) (lf 11745353871) (lf 11745353871)) (node (lf 7010591510958326464662) (lf 936856480001851419) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15503777959) (lf 107212987236382)) (node (node (lf 237595) (lf 94563772039212) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 101164465455116) (lf 4228309039) (lf 4228309039)) (lf 2023669) (lf 98962489499700)) (node (node (lf 57727112241189) (lf 12885606464) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077006856) (lf 17181229094) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3522845) (lf 79171279978512))) (node (node (node (lf 9740205152082650513412) (lf 100066027552796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 15973179502) (lf 12282405043) (lf 12282405043)) (node (lf 1876131) (lf 140750777352262) (lf 1876131) (lf 1876131)) (lf 3211625)) (node (node (lf 114908697043081) (lf 94563637493800) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526455) (lf 140751448268880) (lf 12953526455) (lf 12953526455)) (lf 1957999) (lf 94568939094056)) (node (node (lf 1302559) (lf 864786791604420654) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1153012773601722382) (lf 1581121) (lf 1581121)) (lf 2056427) (lf 12886237248)) (node (node (lf 11611234443) (lf 17046683734) (lf 11611234443) (lf 11611234443)) (node (lf 5436416017) (lf 17181376568) (lf 5436416017) (lf 5436416017)) (lf 3375405) (lf 6715425569931664982032)))) (node (node (node (node (lf 1089541) (lf 9664462864) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 1130533257969762312) (lf 130304812916909) (lf 130304812916909)) (node (lf 778267) (lf 135256305746036) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 95118293082253) (lf 810734797835272222) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 1130511269750145062) (lf 134702591025317) (lf 134702591025317)) (node (lf 15906709733) (lf 1153049061109858372) (lf 15906709733) (lf 15906709733)) (lf 3539325)) (node (node (lf 10537312403) (lf 139646433148968) (lf 10537312403) (lf 10537312403)) (node (lf 2056383) (lf 17180983304) (lf 2056383) (lf 2056383)) (lf 7986913395) (lf 819749701120606252)) (node (node (lf 29140078370853) (lf 9371810779537410097204) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 6125057705276382412822) (lf 581699) (lf 581699)) (lf 17249059008) (lf 17046986878))) (node (node (node (lf 11074117765) (lf 9371657643955939688476) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 1130511268542185492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510321749) (lf 828759099599945766) (lf 6510321749) (lf 6510321749)) (lf 3457353)) (node (node (lf 9731956875) (lf 783713203023888414) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 1130511270958104632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449927719) (lf 878288799225069596)) (node (node (lf 12282224791) (lf 819749695819005996) (lf 12282224791) (lf 12282224791)) (node (lf 499741) (lf 1062946278210371592) (lf 499741) (lf 499741)) (lf 69826975031351) (lf 95668451065902)) (node (node (lf 88859811084653856798556166) (lf 12214517814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 108862657576996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3178765) (lf 6641539514444890226704))) (node (node (node (lf 10134560903) (lf 6715398554930970476572) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 2056368) (lf 106114751783085) (lf 106114751783085)) (node (lf 17114587295) (lf 8707908129171172032550) (lf 17114587295) (lf 17114587295)) (lf 3408225)) (node (node (lf 44531361898509) (lf 86867861635102) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 1130534361507938372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449976939) (lf 819744752982736926)) (node (node (lf 1269907) (lf 1144008871808598060) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 1062946278478807052) (lf 8523341871) (lf 8523341871)) (lf 16577798329) (lf 107214598111286)) (node (node (lf 31338833158153) (lf 105559559405632) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730823) (lf 15570698344) (lf 16040730823) (lf 16040730823)) (lf 3490079) (lf 7084324422609508073488))) (node (node (node (lf 1006739467) (lf 105563585773596) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 16510050422) (lf 16308953267) (lf 16308953267)) (node (lf 1892515) (lf 1099008063262589036) (lf 1892515) (lf 1892515)) (lf 3408241)) (node (node (lf 936828446616682632) (lf 98962489376808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515701) (lf 140754334580840) (lf 1515701) (lf 1515701)) (lf 17114718443) (lf 98959536488483)) (node (node (lf 86441664369572064459407374) (lf 1144009971320029230) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 1153049057485979662) (lf 175926223028284) (lf 175926223028284)) (lf 1711431637323710524) (lf 105558888177728)) (node (node (lf 8633859947400709554314) (lf 139646433230932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309182611) (lf 135253084520516) (lf 16309182611) (lf 16309182611)) (lf 3408175) (lf 810727103401459728))))))
set_option maxRecDepth 524288 in
private def p20476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34fe1d28d3e99f30d9467c439b8ae60e6a690c3a51a4116662668d34849b019c126410f82be043a0ffc19903fd164e2b985928b2f15cc2cb44018ae616620e5c197039505b60ad816c82df056c0b7417582b605d20d8c195036106b60ca81ac835f06540d743b5874a0ed21e2c3a707890a060cd828087570eac20041ab832a06aa0c2c15d0309062e0ae818a830705740c14cd5867e33521d9c3a507650b5603482d49a6f116c69b40ad8ae602b2686c06d1a19347e1d28d1e839b007423e81cc845b04e400e4227844e0c541164ce5884e0fb21dbc4a9076d186e1b58ce48bab175418786670c3517b630f85ec9b470b1c19445a3896e168a10ec1db043934560ed84c31ad2136a16ac19705aa34526d0c2b3026d367e15984111371073e0cb81cf039a0b1c68d42cb832e0b2a324c6970c9136766788378875f0e741d741c1831e07026cdc0dd00e9366625b83be9ae7033c00e42cb89aa0b2a69bc50b1a6d34f62288d3c87df0a4434843eb87d610b41f7453189321014298469183b20ac430784c28c2b1a8c30a830e8ceb016c33a8d8e8d0f065c34346758cea17b2318c6310d22016c6b943b7874a01041db44c3831e130a6cbc47d08fe007225ec4bd077d365622d859a8cdb1a44336846e8c6b065c0e745ab8b5618d26b9c6391add130e2618d7285970b2c0e74d938ba2176a6c8c1fd0651363e0c784c5038119d630f863d1add18ee1ba845f030d173633c84da843b0abc148860f0b99084e10e821306511306240850c8557136c6ad8674826f0e7402c83c908220f041558136877312b41dc42ab855618ea1e0c4c108220f026a7cd87009e19e403b85bd8cb616f216fc4d300c60f1216ec2dd06360b7a683c18d1a9d17360c785cc8b831a242e045cd8972015c0e042ab8cf61732153c2ab06260a9a343c06d1a0d150e23785430cda1a443434d0f86e6343a6c6c00d014d34b62a68d2c9b17362c6c68bc303be2fba6c6c1e303ca2eea6c5cb1b162a078458744f5832a00fc0d544f386a6114c6a3447389ea11cc2794d898d3617ee34185fa9b0f12dc26d40cd819a00726c2c36b05ad360e23884730a19360621783e8999b333411e45a38b4619d26bfc4b7097231520d1c18d005608140d14d7d810a029a6b0c30f1ac21a4a6a1c3651a851876356830f0c5a18726bdc2bf0d1b1a9c305c68d0c1506261b8818882e7056c0b94d798b1e35de1b2850c9aeb06640fb801c9ae70ac40e0463786ca0e422d1c5a30c6e0efa6b8c00f091535be26283bf873e0efa6b6c277065135ae0cb84d10915178e2688061039916ee2f186910b7535a666886748b7318dc34785b89acf101c34c864b8d1a192a6b2c50b01b20fa21dcc3a500760ee26b1c30f0c42358635186148d2b0d441bd45af8d2a16bc6afc65f08c93576198837c875b0e741d64d5b8d1e18da6accbb917be075c5e64d57856224126aac3390af1354e03683e89aa30e7424783d10759353e1468491005e06926a6c18f00ae0abc0df860f85da179e2f3868f0c1d02b622f83750b3102a605480050159334e1b68cd29a8f351c2324d2786a2349a6a5c3330882113c6a4c4671a8f0dfc6a2c6650cce18a20c3c15d030d350e0fa825f04b1350621f846087370da42cc439987360c441cc4d3f808a0ed269ec4671a77162469cccc10cb933e612f8cf89a6f0dcc2cd4d35894a1372699c491034534c60cb81cc9a5f065c26b81cc9a5b0dbc2ca4d2b832e13340e6424d810e093406c4d2984ee0b62693c33306fd349668e86109a27056c689459b8ae6166a309c67b0c2507260cb81c887770e941dd4d23874a0654023801c9a4312a41d946859a42136a2d5c5ab0d09348668e86769a3f12c402383b69a3b1a442f1408982c2022268dc24304820ca2689c43b063205d22eccd130bb1346627b82589a2f197423341d18ae6074426884d50b35345626a81ce9a271a8c32e4d118ca6119a0c4c45d02ba035c0c44d0f8ae6116c28585989a1b065c26b81d09a170d141cb4d0382b6340a319c11d0c66172e33d85ca9a131a443184d0789ae073a326c6a30c9934162e8865e8bf31a5c2fc46539992197a328c6670ca516c62d886509a070d140b945958ae61652340c6810a31181e303868d0d3134060fa825499ff171434e4cfd8116139c67a46a18a361a0635086a30cf916ce2d9868099d30cec6744cfb99821a4a67cc343072132f617d8cbc99ef06640cd832899eb07d41144cf383ae2f2266bc34f19ad33c631185d18d2e17422e4ccdf06f516d62da85c88be3168c2f881f299df03440c44ced87520eac21d441787fa105a675c4ed041933a62248ce789da15f2672c27719c707d41a3832899c3055c224816899bf33243114cdd8692336e092817099b309b41144cd784e60afa66ac4490af5334e0ae813f030d334634785e6999f1ab4315c37b0b6f16dc315466b8b4619ac2374ccd8b121aa4300c6830c0117f635185fc999705740c4467f8a3215f433f8cc98d2e1a52663c621198b1a8c2ec4cc38d56177e33385de99831a8c3504cbf811608a265ec341072132ee1bf8cb98d421a8c3104cb786a232d6198815706fe0244314816b0b8b16d42ea40e782ae02440b580e70707174434b85c482e3056c0b8438187060c0c1c04cb382ae110c198816888d70564229835302f511a6235841908d1) (ReplayFast.packedGroup 6 0x19c0e44e3f83da06d411c4e1f9c3e1a6271ec36108b2162271dc3dd011138e61b28263072138de092816c9c6b12ac0d74e23889213b4711857c9be704446f94e2186ca3882260c47b098108360f6820c9c670d041ca4e318266162c661817e9a3302bc68c4e2f8c2a17dc1044e2d85fa0e52715c4ab035938a62a685968c07177c3014607868a373214ac6070529389e2ce8d0e9c4b0d141ca4e2383da1a4c34d85fd0bf616cc11c820903ae145a710c26319790a5e139852f052d387e325840a817f0f7405f4d85838a361270ec5a90c85386e2948cd49c330d542c34e1785d21a525d0c3631741385619c852f0af537f61a5809f02da047c0918dd9084e01e400e8d751bfa03c40444e0f813a383a709c1f504c20324285837304b1384627e85889c1f025c00e40bf817e0222706c5c90af50dee1bd8e0b99be15f214bc339052e15ea2eec60b0bb938260e58d0d0a0a0faa703c4d10395381618083909bfb027c0b68dfd0451380e6fd82229c030da42ce83431bff0c041ca4dfd8446048c6fdc4ab036137e619f844909ce15f26fbc125054937d62d9851a9bbb0d0c12f8ddc9be714a41524df1836a0af26f7c09f02d937b618083988d0313f43404deb8c3e1182340c6810b1137a62768ce91b120822187c273036a0c3c3008238852f181c14b4de7864208926f2ccfb19a9378e67d857a9bc3192c2034ddf84c637761b283969bb714fc2c346518ca21aaa6ecc09f02e5375e02181aa9bab04ac6e9c53905b5374625281ac9b9f06b40d58471000634c26e6c36305ea0e526e5c4a5007206ba692cdb5051e34926e4c357047a180418743af880a0eba345c0670d15371e25c84da841b18542fb820c9b8b00fc0d74dc38c2a1a4c2bc4dc1895e06b26dfc389065136f625880471a9d36ee32784129b7301041da4db78046199a272c4e503fd366e010804b1b3517362de85cc974708d45d14db5851e126c0d2449d893a0eb26d9c27705b5349669282ec9b6316e40e78471036206bc14c82111a360ca416481c88b73085c14e81aa897b08441944073809612f42dc80729b5f16842df80929b5b015c15781c09b5712bc0d84da984ee0dac16d4da788e206ba6d2c34719e9363e09d8d749aa312940d74d4f8c6a34c40d8861b035d335e25881b0985b0d0c1c8831d04512efe25881ae977b08640d74ba7807206aa5d2c49109b519d625c8674974712e40ee81be8d1709443454ba185ea0e425cfc4651723185c32f4b8384ee0a825bac4d51a612dce352858883fb07f42454b71885610cc1f64b6388f213ba4d0c367072d241611782688443088423943bf9ab635ba155c4b7077e123c155481588be332a33ac48f09b519c60168d50875f12641d74613805a0eb22e0c613000102e62e080b88203054c0a888150ce204040a68675177e159c1538b9117062f1c4828291177524164d084110aba2f2233ac0350cea2414251467582a619d25aac34502e1279e1b38182902b040440a890581ea2ee240ac0630d2300d403e46719782335c5d044a380c201f216fc691185904065e084a3174204040a88bbd0ace2e0c5e3840513cd04065e084a3029a054c5d082df17822d541f5881500f204045dd8bc312221a3c0ed8bb685bf018c16f86710ce60b745cf8b6316e62dd44828b70973f0b745cf8bbb178624145db4ba197422efc1e38bbc9743018c3388bbd07a22f0a2e0c5c10b49125e1238496920b0abc0ed8904973f2e945d08ba3174e2e7c24780530cc9128e6a784a31b4a363a6a7ccd7029a353c0a8815307720fac5c88bc116aa369c03c81010d1e2f0c5c18bbb178e08745db4da7854e1fec5dd8b8305222f1a33acbb7177619d41578b908ceb19d40ed8bc28ceb19d45df4d4f80c6353a6d2c0630ce1335e01d8cd709460eea6c7c65707d5335e5e08d8f00c6335a6c7cbc119ae353e01d83c508e20eea699c45d0309345624f84dc96ab2d9406f8b5499df133c1e246978d2e35ba254c4a9077533ae215843307d1335e5e183cd177d30be04a801c8d471a946648ce88d2f18f42f681be8d2330bc0ed8c228d1f091c345c4d11a611a2622e83751995172e2e580008d071174665467b8ac60e62339c4d7078919c626583c48cdf110c2324667879e353a073c33b01cd199625c8d148cb7013434841d1832e074232cc33d19d5195e26384dc87df01341f743c1873e0f020c6c18d1a6505a60ab816882f305640bc417d82b205f20d0c18d034106960c681a482d7055c0b5416582ae05920b3c15702cd0ec61ce83b08cab0b8c66b417f82b205fa0bdc15902f5070e0c781c2837f063c0df41bd831e06f2316c37119dd175e31685d68c3f199c33245a78c3e169a2d6c61f0b5917d632d85f48b53196c2d445c38cb6170a31fc6830c7d17be34185ee8b8f1a0c2e346178d2e185a2f9c6970be5186635186188c131a8c30442758cf609d2322c67b0d15181634486048b431a3c2d0446f8ce611ba321c67108dd1906337846e8843196421046198caa108230bc65708410f6e32283da8c0b19041ed45f58c860f6a187c619061d17ce30b830e84eb181413a41f38be607ca2d3c5f503e500062d380008b4b169400045a18b4200022d4c5a9000116b62d68000897b015425e45e380b6363a16fc3a705bd125e0cb85e28347125c0d14d6f80b635ba683c1e11a0d)) (q (ReplayFast.packedGroup 6 0x117c0568e8d0aa63b9c06582d50315032e06880ca9dcf069c09382a696f32de47208c3e9dcb02cc1ae8e869c1339047044ee396d639045e74ee1836a2f3a76fccff19a93b7605988ce9db739ec43e4ed98a5215ea225c45f19a510ee225843a9daf0d4c73d8ed599e20dfa691c13f1a453b4e663837e9da3331c0be4ecf86a20d4c45f41d183a2019c40a4d29836634a2673c33319ce1a7c2db8d271309339e4a98ce713e13b264e089851d92245a766c08b0b253b2e26880691a613b260da82e7187d3b1e60e8c150a1e3062762cd0f0ab634da18ac321062a0a8a065c0cb00393b0e23b847506420c540fd82a50546010c760c12100393af612a8321062a3af275fc4450af914c629883ae9d7b0a8c1528043035d3aee27689529d7314a42bd8cd5088a224a75bc44911193ad61b98e8d03ea035c69182d585aa0972759c27900391c4e3b782e70e253ac61738c6c9d5f08dc15a81789d5b022c0ba45b58b6a18a2754ce8513f1095612a8ea904b107f667b81fd06513aae1a9834f119d3aa603386349d4f2da44868979136a3904752c1b517993a8e13d83289d4302cc0be4e9f826605e2730c57b087a05d2154ce6105513a761948cf703f2122a74dc06903a13a661a3829909793a5e5898bcd1d2b01840e44e858ade3a12749c26b17cd3a461378be69d1f021c0ff4e8d88be0dd42cd4e8b89da2f82673c44519cd3a262a68d369d0f115c0be4e859a1e3a0e1368be69d0339c444d4bbd807e2ef273fc13308ae05ea73dc449193539c6674844919fe326a736c48b1c22071c16c4e61864208aa708c5490a9e122a6fec34902e11a061af86809bd30cfc6f44df7958a37f2155c3c905550ece25683b289370d7c7084417889e105a0d2c49b0349376e1a48df6974701345d14275832609d20f9c19103e5169e0c885a68be306442f84605874218121edc3a107b517d61d085f49aa711646ed4a0b86b6354a2c9c33f1415127622d8592806700cc24e4e15888a38521d7c031075d37661a58dd8878301641e04d558b923552316c15d0c59348e22e8d22977f011c5df467380da19ca1dbcd1f076e088a6f9c69f1bcf16dc6934ddb86c2161a6b8c33f0892174466481691be633526a9c4551bb50de619783789a7311646628cc102f60acc2c34d2386e2035c0c54d1588a21192562c09f1c6d2a961b68277027e0bc454dc54d05b52a36227866e883f33042c48585083e0adc30a4a8b85ce0e0208ec07f00520472544c0c701fd0e5e132839694f7114c2338d3d0cba13dc6628d43015e05f2537c45d14cf031c6654a3b88ca28a669c85869437117c1ba8596942704fc1b682d6941b0d1c6f382a2941711240b545938a0a152c2c9469782d6175c34f857c894f13fc24542c3894e138a160c2c3060e0b02333c0250922199a0d2c293034910c602d84308b5700446b84431898a1a5a1d6c48f07590c8e688857c8597194c2be416194ba0584539429f80ce39ea0b0ce77062e0c8c0b0829f059612ac71a821b008606b41528567087239b421844399536286c50681db142510c621c8161059638d400184311ce10b2e14f8e77059616ac5098e7f1a2a286a2d5ce77053e0b2c2d58d15158916ae73b829f0596345455242cb9512282c50681d314250a7e0b08e77059615c414f42cb843611ca14fc43908620a7c7368e71086210e46a9829f951a3a0c50d41619d0e3a1474080f9151612ac71a821b008605842b885671cc105860d6828302c2057c6918a2914ce29bc51d81dd03ca0f4c52c8a6105960a7c53f8a7b0a3e0ebc298c5ab0a612a2e5458e849d0f3a140018e3515153a1673b8a069d0339dc5038a8b095638d410d8043035a09bc17e831706460a942b38e7d94c207945374a9b9d023a12545ce7d0ae23454544ca8b03be07645444a8b953607545454e7d94aa078c5374ac5958a078c5454aa583ca39f2546ce87154a07545464e8783ba078c5444e85958a077454d4e83941a075c5054e8183ca07645524e7f83c207945054e7d9436077c5464e7b82c2057412280d89cf309141f84e779cf239dc68ac4cd1a2939de52c815314c2074c73b4e7982a6298453781e11cef295452e8e75807238d610d8e349ce7195c1f845bb8b76341a738c68f07d939b612280670d1e39b2515c15f02c228aa737c45902f939b621c84311a5e0f9a735c331088613ca734c449067e15f2733ccc706f934be0368d2e8b97188c1bc411d8b960472515c19500720072514c15f02c228a46918a2a96c7127c5b184dc945700840138a2a9cc30c5c1918dd11cc2010c1524a29804a00845144d6b895613ba271c4e31ad5365e0af81611b2d399626684dc9cc7114c18241cd832e0732730c15f02c206bc0ca84750039397e1a9837c9b7b135c0368dbc853f0a7c0d64e5d869e0aec312c37d0c16189272dc199032e094a4f1c44f08a2278a72cc36d027e060a0a1c36d0286060a72bc443193534162218c9b1a0a119272ac44319363414233430582fa083e2ec84648417083c182820a99370cec048816a969f326c5a783cb1941394e2a6836f1ca3116c2cb4537824a0a9a12dc4a709e2120429b425784b60c7412b4e37869238da727c12b015e05fa726c6a70b0d392e65c85869c9317f411b4e4789aa072a722c36504d138961808e249c6311641b0853f1c61390e1a08e2c9c83) (q (ReplayFast.packedGroup 6 0x3b5e2b587ae9d873b0c0ef81d9176d3b0e58881d3161d1ebe3d781db03b22c6a3d7cbd103ca2c423d4c8fb120e229c49083571a251d16615815d0f520d1c1ca854f868e09dc0fc82d91d623bc42a785530a1a0a8c0ca82111c220ca43d7874509fa29e23d4cc2b122e27043d4898f0e8a1d0c721859d132614fc7618bf50aa63b9c2e14ec38e8a1d0c2e18ee71d86158c2a981db18251ea61a3815d036a296c67b8e430b3a3b0c2e1848708fa1ebc3d485510a7e2f52761cbcf034e3b9c5db81e10ac62f42615c0db04d9284e09f8ebd14252cd66288b3503be30aa2e1c45d030e170c6654ebd85b61354698806703053ad62c38d710d493ace14f8a309d6309dc757c54d05b13ab61fb86a099b30cfc66c42c18c160b026eac369072934e6034868e9a1b0d1c1948ef9024e35d2506c1f504a6340405784f71a1a39ba0d4c1a9141916567038e470b2934de03086349a33072472080690305330e661849a9a2713f47508d0d998638f2678c3770175338e22a849a9517381c6868e4107d518b613b8ef10c3615d4316494d866615ea40ac31b04f20334665462d84ee186c1b585771cd9170e09c80cc8a9706741514165822205a40b28447012225620e8c37508be074229bc0b31d5d02ee17f80ba84f72a1c67b4175836a3b72069c8fb0166229a05dc27b0a6e09dc6ed8349024a0a84257852901a602ec691817506a6239229bc27b024a0d2405d83330a960d541bf86210c4633042fc8cc90b8613b42be8ead0a6d170e4a08a0b12b9152e06d827b0176034c137854b0b3e273c75889208a970dcc687850b1a6e154c2a58ddb0642095213dc0bb01b609bc13d45078a0e22da13dc27b01a62f9c744859e8a0f39c441e427b81760ccc13d835506fe18843118cc10ba23b6c50585b484f702ec13d80d301b602ec13785c31a1e142c69b85530ab218b428384d917bd1dbe738887c8c5b117c1b98e8d0c5a152c75e8ec304a905d619981af06fe00fc3118175199210f42bd45378af2082c0ce85290a6d1db66a98713998605ea33fcd531baa05ea2e1c333137625341a78ed48b6b3bd444b4507866623e44248ed7114d1386311837e84f724844e785b519e22a2a068c19b1d6502ee06980d10b02167c54280bb024a0d1c13d82770c360a8421a8429085e10dc55e82191a2509ee1aa833306fe188466081e79382282c4fa40bb81a216042cf8a8501a609ec068835506660dfc31185d10c42330466285810b3e0d1c10080d3045e02ec5fb81e705ce21f446787690eda1124775859302d211647378e3d005202340bd80b109f207cc08485a883cf241c69c88a681770ccc1aa837f0c460d1c05d8d711e0902ee199850702ee0d541bf862319923ae477386270bde17440fa8347040208bc0cd82791e0a112477585930afa1384045808d09ce08ac0f9819d0b86079c38980d70175079e0bb822f019602ec17389c081772df406e80bb00a6079a283c35506fe1884660890714162472280ce3d1a3239ba068c0d113f109ee543861a81a3034c068857302b6186c06d83fb1382245c4f482e709b20fdc6878d370ab23232068c0d31d6a3a241a783730ae607d41a383331d561dac43e876f1376057422480d107ee338c27b85070a0209ec33f848b09ce06a4112824b10293ad60698373068e0ccc1bf86210c46331475a8277154a35c444b883d08ae05ec2a6812b05b53b6666485d10892164c2be808b09ce369275ac33306fe18846628eb511ca270473f89f49d6b034c66dc50b1d69085652e861a81a7036c10a859f1d26034c4c24cd9999217441a384491ae2164c2be832119b1034e10a83331e060d541bf862319920d1c2cf80d31c6e336c5f38219087a3b6429b40d39e060d5410a833306fe188c2cf80db01a63c1c1a38d7110fa09b475888489e0f0ccc1aa837f0c4633242e8834706423c14224859319b215f2782c35506fe1884660887d1416225a781c21513f13ab621e8eac9e0310f466e41f98aee07e41944ef1868e06a429a82a281a70d441a3827706660dfc3108623198a33046b8889b01a63b2477840d384ee0db4509813f05b614e426a8587089a062c0698d309d5f056466285fd1d5e1852779c4f707d93a8622c8ea0883f107c11c45b592be39ec44d40e98b6a03a2778ce6f107908b609e822c9c13017403e4215842a382413b836f0ae60ccc2258ecf06fe18843118cc50bf23324778815b069204946ed8329054214a40f5819d0af610f420c817501163bcc103817d016624aa779c659116d3bc67798eef925639c44334e6189da07b410442158ae6382413b836f1dfe3bbc767834706660dfc3118cc91ae23b240ad81251bb60ca41508529042a3982777ceff04ee3b3c1a3833306fe18843118cc5199235c47788ddb1dde3b62778cef110cd3bfe1b78277027e2a6a66cc08b09ce3362764c83d0166219a704c0db04da0fec7048ec89dfb3b546704efb86ea02bc40a4ef9868e0ca415081a71ae93bde0d48535054d3bce3108623198a17447798ef11dca3bd673d895c9de722dc73d883c9db73b6c4a040cd81a603324a6c8871cf62532778c83d1dca225a777c41902fa2392776c4490af93bae311862102ae35c413886149dd30d740be4d73999215f206ac0d51ae50b56224833f1dbe05a2162c237061a0b12068c15d06ea15cc671827903ea) (ReplayFast.packedGroup 6 0x14663cc879d003909366788dc5054105d65b385d30692034c2cf86031a322cb419e851904ee0d8c12688f313fe13b4222857d0d261a6c66285fb02ea3984294854a849b146419e81ed165a093447584ed09fa11142c286930af9146625381ed165a0cf428c88f30a6e13b4349857d088a27fa28cc33d03da13b427e841f0a321a4c11e857d0c021064694c6a909353466069860316ce167c45f8993067a13b476d827706c619fc4c586931d7d0936059824c8cff11641b08cc5198219fa686c36f1c5133c615084af054933b62398be0902b117440a4129869204a4153803f02d930ae6c4857e96cf034c5b380db1d2516165968cc10bfa107c2c28239094e14e46944175867a02cc0f6817d02f2106409584ed02ea15fc0d98e490d252d9e1cc867d81b6034c13446038c0624aa2e9c5d31119146627685f70cfa146220fc35f0bfa107a2e9c4490ba62d9c65b8c2a83730d541bf41b7837206dc70e420783da081a5b3c0d31ddd174e0698b6712f2174c4a44b6796ce32c61b48b7d8b3a390a5b3c0db01a63bbc5be836706822d9a642ccdf06fd30ae069895297bf09ac5064bb999be33525dac3671995146632c80df0a312ebe1ab835f139d2dfe22e8cd28d0702bc3414537998a14dc75089ce96fb034c30185070ba6344c44d45d383da024473d85d30bf619625bdc4ed0af1180e4af8d13116d09361268ea10366180a5b4cedf1cf51dbe3b789409663078462140e581220392596c35d06be23ca301c603046d2c865968b2103c22cc25b3c26907212d863d78b15179e07745f74b4b828a0552585c45f19d91a1e34383f0961304f46994b059c0e3122515c1d7179d06760ce8edc93cb142431a8252910b05046c2476d86ce0e522aac4d10a190a7e7038bf2849b11641b0827705b205d429c812b0ed9090e27e886681a70bfc12680d306ca0dcc14f8243141910b6216809901110a7e67880d3049a0d94486836b136a0dc446b837313ca0d3418d83470b3e2f5c5158bf7053e076c6108885182a15546ed4a0d8b3e2f9a126c0db01a609341b485811d5233c4069824d06d225e41ba88d701660dbc5a589b5121a391c72081c91d2a28345858b0900d20acc5824b4b99e2034c126836912f20dbc4da890d036a28341ba88d70166036c5888bb516cd12760668d3285370cfc670424d99e2276417e80d306c6127414d836703923a540348399049a04940aa429f88b23ad46b882b9053d1276069836706c61ea4253829b07322f645e682b103b62f942ac8bde8537034c1b3836307121ea424e81cb1c0e391c7208e95099a0a6a24ec0d306c60d9c25380d306ce0d8c3d4838906360d1c5eb849d036a264a24ecbd717ee28ac0da82af03b6076461088bf093a305458f8555028e0a92589c1b517ad2c1e285825c8e270d8422c87131c7928ae5eb82b117ed283603889d281a733c406989d8940f0f245a540d385fa034a3c0c36114191d1619f8ed881a733e4069417584ee0b5a069ccf101a605d417e878102ea1d141798d188f0325e446b80b305e23a9a3a2ccf10e8a25e40ba80d30f020bcc75289b48f0333c43a2890c80cb061c0328cca8e8b0bf40ba454f868e04a4050816c8a931a4c6608a0a89ab2f345b4823517c510e6211842707e10a7e2ed817a849b06cc0e58e071c8e072472084cd00d209342ce8eda849b167412687a906ae10e40598ec911e60a7c27e88ef19822ebc642840f0b1110e65838b7903ca2dea14fc449067e0d1c2e7869319c2164c75c857d0222022c15284e7064208a2126c59d1dad05d667880d302ea0d1c1c889790f02243452f8bd914ba093413b8329053e0b6c26a8d3100ce050c5b480b311ad0a7e5ec824d00d234c42668bdf03c22ee40d38d8e849b06cc0e58e97099a07945ef4175868e0e444bc834707221e044868ea514be2f6452e8bcd136a076413b82d71626017c09d8d0c81a7034c17e8c2a81a710e4615817501a6245c1a3839504ee0d1c778824d05b613542a485591a6201842d581f91cfa281a126c277032e0d1c06d80691a5634c4126847d04ee0d1c09d854f1b16069c10c8211003a365c14f454f868e051c15081a704320844515801d053f0ca421b8088849b01a4695829f049a0ca45318a7103ca0534504443982ea034c13b813f1d790a6e76d84391dae02cc47984fd11de14fc65840d382ea06cc7038e471c820724034854f01a6072c2668e95068e362c10c82111b2a3a540e584cd1b1607240348e4101b638dc0aa829b1db63b5c3a280b31d9223cc4778d71161b1a9450547459d6628cc19440d381a6241c7718b6105662db22a7cd1902e910e65868b7f03ca2df20bacc2b02ea1d141a3839504ee0b6416b83470ab2154c2a782a5028e10e23a2c1750e8a23ec4538d131d62248276ec11105412ed602e807d000a0362253ced712e50e0e2ce839482eb1d140ba8c2a81cb164c1c180e4893b11641b08bb502f60ac42ef86ab1aa5100622d849d094e10020bace430b3a1ea476d8ed702ea06d452c4edb92e6263c4c988bf1727115c1b08a0b02661c4a0bac1751dae06d45e78b930566156c5ea4ed7919e273c689c35d1a2505d61a38ed71db604840a3814500ca05d47618211065228240ec8a5a9db70d1c15282a10ac608441948a5b14c6076c5384ed784f2051402f80651dae05d65e7817516d5)))) (q (q (ReplayFast.packedGroup 6 0x90c14087d70fca067c1a284f505021f94276847318792dce30382428087027c132816d1a160c741118229008637ea121c243134d2c1627e8e3e8487090c6f642f789fa2c12121c2f71ca2299c667826504c6365412189211136257c4c989cf066e067c0f68273061f13b471742439ca2299c17b826504c636546678b73187221f442c886704860cd41874c399ca2299c17b826504c636545b98ce112e624ac172819f187224aa670ce5114ce0bdc13282631b2a2dcc6ca8ce112820b9411f4b73999e229c47c88fb120e2cb622c84fd04e639fc5b942f79ca22cb44d788ff10e236446f4834305ed37a649b84ed08e632026c8ca67118e0d841328263126e25a4670c4fd0676388a596c3631ca2299c6678e7705c237341cc832b0686098c73e8b2d113620f442c886706c211646c84b2d9cfa37a44af8993033e07b422484ed165a15fe7308ce10bf60a1c34d857e9bd339f46f4845906c226144a98d9189fa0b840cf8ebb03da082471785f91b2139f649088a711f223ec1b084591cfa1a9424d4e7785ea2fda6f4c8a7116e22fc0cf81ed1bd13946140881e98730c0461c423f860208fa61cc4ed1871089e19f85d11992164c776808b044d338619b844909da18547178693051e15fa4d0c1ed066e05641ab8273089213b430a8e2f0b9e1a4c2bf829319c1021e04389a094cf11741b38a668bff13f422c815904e60d6c73f81ed0d4a176c2ff858b02f60ae411c4dd599f615f2695c2731cfd2d9e0a081c505b913d627a8dd702d9129e4b488bf12e63a944c7430d861a129c245410d821a0ca22d5cd2b1281152e5b3890711fe0b8c48642d181420b36091816c821b0b440864149869e152a043ca1b068a1db41ba845f030e0b3434480ad02b615cc0868329010e084c0a4816c85030a045f344a78b56005c06c4281894e036c1408d0f04d90a0625383690502158472845279cee08aa140c4a70a4e0d0c6ea410d821a0a02293cea301b63a42140c527050137260f68dc89d4b09cc15fc359057d3a8e25380db06020e646878268961f13b40cf8bf11c562eea346c35b0a7e2c3c3468df09d43072474a806902a9333e0ab815910792c1664381b5160931466678a0a8d2b0ccc1718e1519be1a5211fc1b5047e381c6284e97826635ea253c9f9094e02ec4d344a7894e27641aa8e6f865a0dfc3118cc91c2a27c23d4c3671bfd129e73783431bba3734180876d17ee129c17287a89d270d6c5874e4585ca3b8264ac36b1929370e72283949873324c7158c3884070cd4101828f050a370a17bc36305ed0c3e0f6830e9d0b25a417189729d030ccc2be4b09819a2c2400e4d918d4a17fc2c585391b2139fe0f683350be526861a289a08aff0ce42bf42898bf217cc14482089cfb07b419e85f90be60a147304e6f88e63aec60c4d19977634646704625829a061a2a5c2e30c490c3600a800f01b108de18682710a9608da2cdc54d0b35089e27382269cbb2da4311430984be0d941a1830899cb108c6724e4984e60b8c72e4e47998a33042804d4381ae350a587c455161d38ee67e8cff1c2918ae19f86a50d5a0e4e127862a85ef0bdc1c94d91861a09c46c84e0586ce3812714c27d05b537166628cc102ea38f40578dc49c3b115c5004dc589ee09726cbc0ad04961a22265c4cb091536565d7897306b6264a695c1ed12e5093e19f8d2a810f093c0434d9185b206cc11c4d7b86b614fc6bd8a0a9b1f0d4c1bf4d31895634c26c6c225007e361625281b09a6300e40d84c95998a330433f83210a010c260fa8b690d4a176c280423f89fa325211dc23f061208ea695c5d1199233841488cd48c4b189432a4d198526335267ec337088e046c0b44ce7869e0df25b4c33f089217446648b688a030d842804c0d86b239fa5b4c59319fa15f22eec04719ad0afe0998457057e17740bd4b6796ce265c17489b496cf0b94173899c94570ba46364a0d86ca097c1c940a5802a0024052476f94562fba284c03f007a0a82283c00d0006029a1c1c45906c205ea01ac035094505d61b08e6e817705d40c480ba82cb0d240f340d396ce00e415040bb82ea02ec7448383068202ec177817506d60e5413b80d303ce16740b241e7824a093471b4165868202ec177817506d609dc069850719ce19fc28485cf02ca0a9205dc0db03ce02ec742838381a6036c1378a0c83cf0bf405dc1e701a6036c05d894913a613b41fb847307f630320f3c17503ce0dcc1a083828d0f11cc5f845b58d0e09720f3c5b51c6e049406989f911ca036c3b7812b06c211640bd85df0d56079a3b7c155006a363403e45b581a6141c3b78ce708b2034c2da8a0b112e39c44ae45b586b2034c35286ab0ba2177c0bd81330b6905960b28b6910b10596069833f02c91426294817506d609dc0698ce70a1219fc42c869319a9339e740895e96d3173c73d888c83f707ec71d45799b1215e25b3c2a119e206ba588c4ab09e12c3e29f858a93ff09dc29a85331cd927962bb8d908a130cf413b85291d722da4349867f1135140e281850909151e7609082a48cfb14dc03482528c0715d475145d3807a00fc153453793ca0962272cb1b1622075c587417582ea14da043c08709c905d617e81748b0b0cbc1bf454b83660b5a0bac1750a6f034c67389d882eb05d42ce8b6682eb174c5b381750b3e0d9c1a4867d0721) (ReplayFast.packedGroup 6 0x177401c8d8500d636ac009805d00be018407d81ab079229c20d5c42f063e0c9456d8a9f146a292c5708e7702a6054455f8a3f03170a440c5406b95aa01aa031c01300ba10bc00880490aee10dc2ba819503560b5c57384a500c6122a16bc01300be012452680611542017451b8079050610bc18f83251cee062c0a98ac08317062c17081db055e0b5c3e888a1016635320d5c0130506017c03081ab079212bc17084cf09960c6419284351495133e18c8325153e10d60a8843489970abc0ed85e2895f0c64192815302a22afc21ac3b9054906ae0d58a70878710dc1f841ab802601740248437085e12947394063898e0fc2009c0390092004c23a81b106320c94031856714e206ac1e48a6a83570e94534406b95b60f1c5794013807201f4035801306320c940ca815102a60f0c707824d03550f0e01c8437064e01f4035815302a215dc18c8325011203c41e180d319e213bc114406b80720c9421a819500d600721e1c327063206ac0d884ab045101ae0a68151021d01260248d1f14d101261d385770aea0654024848b078606542ba8577074e012424584cf09a60f4c0358a2116222842035c195074e0c9c1928435007216ac0d7814d02a2043c00e8e0f017d018e0a881530549012626983d107a612bc0248a1915ea05340a88153149e290c3398ac3043a2a8a024c4af0956123c1ce831f064a0f8459b804900d601b40318a05141e287c5118a0309720f7c51084df046a17b4512856105ae132a2f6c18f0a3e0ae423781c38bda070a269ca7101c7065425280e2899715d42b984d30aa1038e2bb8575074e132a01fc03f043203bc6be40218042038c03a45a3879e01342d14ae58aee2b92588c5770a1e287c572c21b16212b5657283cd07a22b52572cae507922b6273bc4b709722a82728c48f091a2b822cac0610b29392e24783c91b0d38fe1a2816c8a630a442984e23871e099a5dbc4e503c607745db4e1f89fa34f26f8c3f9016637c2704c35308a635226fdc33d09da0c8a6f8c45308820e5a6f5c45306452df63148b358c3e19ba307c37516f9178e30785e296532cd40ec81d3165137a6382870905c61c022afc5590abe2fda69bc2ad1a6d377e1fa89169bbb2eec5e781d5162937361998efc9b3b3b546594d9586aa115472581b89b27098c1cc4d918eda0e641a18268985330a45938b4503a62cca614cd9103be07646144d91986e07546274d5d9c120fc2514c451145131866498c3d03a631826aac32d09da355269dc44908c2194c66a4d298536364c0bd4d0f866613b470585848c3b07b430e849a98df38542978e1e96872d0c1e983cf18dd34360d581ad000611c431a4d0b8b6e0e0265fc2f31d61199e0f18666989b0d6474f403581ea00d20fdc4411d6d069601781a4819f033c0fd4a7b86c229ea191c441064512861988c4c835312840d44c8588a234ec2324c75867a15ea638c45108a622a2165c2cb08c9069e09381a7054131366ce816a98871144229844f11e10c1605983049873114422987ca986b17442c9808b068e0c8611483211ae1309e6b88593064232fa612c3531ab92dce0598ee88aff15fc2334b4398e20f2c63a4045808a0ed259ec4511a912cee1988d4896732cf459c83c916752cde23883c4965b37ac3554a299452119a053c013000e029a591c19516452cae217843707cd18de1a08636964b0cc40b54b2383320892590c43f13a906e619981b8961f013c15545d38ba635f2582c443087e222251dc45106aa26861998d46808b011c022494d88a228ea47fc3331cbd209e095820e8edf1c8c04886ca8c0f1dbc5dd4603868e3a7201ec03d1d8100de01b8ec08bb304cc10745ab80c6165601c807c8aff17640bd420f88a6083c0bd45018a0216542bf81d703c62c822cac50103ca076c590457f9646077461245018a0215fc0e981df164115fe62681d51685140661a8c2703b22c92154c12702420332022c3470082011415444a7894e30fc62181e51655129e2538b3d03b62cda253c1dd03b2319a240c2790242043a209c333190a25321cbc4670bb205f2187c34902b612047478602860b0d7473142f788a60d4c18240e981d20e0215fc44f0825090e6608cc503ea09841b58500847f0db4537423986aa0d4c479410d818e1a22021c9a7008604341b48e24821b010c687836908b6043411f80431a1e116c0868a67199e0da411c8301072a0cac12182bf05ee0b9443e85ab12e62504224835d033e13b42bf42f79a1e116c2cb85390486129c6878595179e06d45878940857f22dc45f88cf033e07b4276827306ae38ba121c8a71092241c47c89a111f508fe1a183968473394c021410d85021f5c3f9880106d2165c29c839b09ee15cc686880905ca09cc1ab81b51be218343008239047607ac0f680af0fca0d0c08687c904e60afc413410d82ba04340c540438502090c1a28043135e23fc4008a67118e377c1b0845912d237344cb823f04ca0bda11fc8ff12d2265c4d78937160a1804694404384860d14140823f1052299c4798ddf02b2264c1ae8607008624844c989cf04e6257c0cf833503da0c3a11fc243068a0a045b9823f0086377440482730fae0b943f984fd0d1a209a11fcb7304860d1461c8a671bbe36541a28ddf165a261411f8ce185ca270211fc23f13812cb6453890711f223ec0ac8b2c9873)) (q (ReplayFast.packedGroup 6 0x6ba1d6c22f074e3294655843518ba10c41d681db195a15846474435848e31e21d6c3a5193a123c1d38ca515ee2be41178475001610c41d681d7191e2f0463c81af0362092474c43cd84961cd41fa83cd0eb2156c2b78735086a05340a886368eb30e9c1d28c9d194a0f2465541678222022c0b346e388ca197466087a3190a38f41aa86e28e6b11f4241850d09ee06241f9824b099211a237ac45108a61bd2264c4c90cb91c9600983270632097c11240d7874e0ea422e80d707d11b9621f84648da70d141c846cf81c2092a364c0c50d111afe6638d268d1704cc5ce45a388860cc47044463874a168c60040e181c2118c08686610ef61bac332c441066613ca330c3690cc918c601686c888c7118c1fd845b074e00441d480171aca0f9a312c02d0d7d118e34486bd07c61a2c0c5845b06ea189421a80d70e6a1e2c22787890c6210f40c38cd302561d7c1ab86cf143614e420b85b10cc2118a367c59d1a961dca35ec0ad0ab63a3221ac3a7074a10d45a783c9079e2d1a345c56b0aba286a332c59d1c4910d61d383a5192e10d465046579722118a31bc3a7074a300c5ca8bed18162fec6078b8502123682319cd4506f918c60ae8573161517761a085dc8c2709dc1b78a9a8bdb2fac58a83cf17dd179e1e58b1a8bc70ccc70645dd84ee0bbc15245ab86ce38b22d1c3a718120f341e48c148b070d7c642457f963e07545eb457787f2119a2aac02d0da5134e7618ddc899f197c6648e1489970dbc65f44c999821e8c71e86ea894b074c25244c789da1c92257c6351ab112961588706892b0bec31b43c789860ac42f382ea8763108c0b841ab88a60d642bf40e18d9e00b63c383a70022002c1d283c7079a00b45fc8bfb17fa0f3c58b807d01f62f6a016c787078e0f3424a83cb0792302c58d815317de00b404580f70b2605442e885d7170e197c34f846919aa0a440d5402d8f0e12541e483c7079a0f2c58d815317de006c008800b002e2d640168151029a2e1c5cb8109094a038412786330761129632f84690a310ec666480e119aa12641d844958f0e0e9c1e38c03079a30141e98b19074e0044005807d01f62f721e6c47d08ea13721e3c787092a15ac1d383a5078e2fe41e68bfc878f0f1c1e88c04892b0e9c1d28c01078e302221ac3d3140d0f0e0c881930be50f061ae8df0877b0d0413b82ef1ae10c0e1aa837c8497006c008800b002e14620d5c6bd01761d620c5c3f90d69038e22984510dca04343c740e18ba2332414d840519a901d620283b080d70b246d1404b809603841ea807480c72d0c59c4055867a13b4220857c80931254309403f867e172473440139a3e00fc02480e3156e012401f80e300260fcc2bb8437085e15cc5728ae90a22132c575404980aa29c428a8013807e29b402a84e70316004c0248ae700c62872024c4a501c6285c6e58657009201ac5754013831600fc0d58ae7002615b45784013807e004c69a8ac1063e0c9426484cd15de0f0c55041ab81c629c40c5c18b14da00fc53583df14f1062e287805480d700e427b8437085e3572031c05f14bd0156031805480bf03ec2d5405583162aea01fc06b00aa0ef42bb84370aea10bc2b98195095e00fc25284c70916002c6a8850d07d21a2c12580d7063e15cc3d187810dd500fe257830300aa017c55c818b15f6125400981ab154e10d401f84cf1459017e25783c10356062c02f8515155207740ed8a1f02a62b221e0c055095e0ef41e0868b1532017c0ee81db1422054c55944cf8c62184a181c57706062b6c25284cf09de2b72267c30315b6015456c83bd0aee10dc21785730a222b7c55a84cb898e143412583e8895f0ef402a8b2a886b0ef41e0c4371b010c0e02a8ad9156a2b9428a8adc80d70154536405f8026244202eca5b03b6298a02ac06b00ba01541f980130ae62a1c181855b159e07940ed8a2500be2aba181c9151226110422884610cba197c6608cc90b0e160c181850f0af90b5e027802300ed017e2ca80fb14bd017602a856115010156009805d00aa017c16b8adf0aca15bc72883c103562ad216bc0550ade017c02a805d00260c6418f857305ae29e42cf8391035610d454e8a1503ba168c7254435891e0eb452d42d794f2123c29c831f064a053416d8a63002605341d682d70566291216bc9b90822291c24b8a4880bf015402e853900be004c18f832515fa15bc56382d7029a294416d8d9e85af2b1c29c831f064a287416b8aa707870b640ec8d5687832a7c55f83ad80b6199216bcab9035715dc2b982470aa9015602e805f15fe2c0c5718abd091e004c2bb8573035611c428683e3045e091c51c8ab100aa10c433281dd15a2054c51341ab891e004c0d583ad0c5e34246ad86770782361c52982d71a722ac216bc1db03ba2b440a5c14b144d06ae00f802d035e0864517418b8aee35aa02ec06b00ba143c55e8ae51601017603585730b3e15bc02e850f14e901ae02f8a7080bb0c6418f805c80c72b9453a405f87f6017c0798a5e80bf10bc1de84a50cae0f0a024c3270632017a009cd1f002601245358a09079629a202ecae50721004e02480390026018c6c28dab00d62b9c02e8aec80bf03dc07d822880bb018473b805f149a2a8402e8a37085e0c7c192807902a60544560818b148101ae03185dd007236140358a6907922ae2035c04900c6) (q (ReplayFast.packedGroup 6 0x65c0ca85010d8103861b581f504b2056c1a5832904fa09fc0708099014200722e1c4ed0fc115d605d881685870aac37b40d784ee08542ba801301ae0b0c15145af9cce05ea2bfc27705e20a922b8c3531da62dca2aac0c71a6514161b880c50305140e22786e489ff0ccc705837e89ab1144268c43f099316bc70a40e183ea0382159c1f5005a0984070c25319ea038411140538a0a13fc02942af85660abc62344c397620ac45d444a585021aea24ec21f09e111ee6658173862205ca175c47905e609dc23d847105d512361998d8e823b0a6c08e859289170ff4227841489071344123806b0395002e005860281a3002c06842a980160aa201ec00b007900de005803688c7002c584422d801608b221bc00b0939100600589fe87d3002c28143e3801610021e3c00b0b850c96005881481ab002c06a40cd80160332065c00b019507f600581fc8633002c31642c380160b0a175c00b1cd907be0058e1080ef002c7074061801637da02ec00b1ae9014e005848a803b002c00e4025897201340ef802500ee12442e6402b950e156c543846300c212941f4802b064a0c7c16c805d00260c642b985650546120c029859f14b6295c5318a8114fa0f8c1bb818f09721234158851f14f20bac3a5899909f219b4308405394b615945318a7d14da0f54504814d02a2291410e8a3c8057118c2528061150e15942ad805d002600ac1bb8a5b14ae298c5198a81091a014c1e3402b8aca120c009832506320a8c18f855b05b201742b98a5b14ae298c5198a8114fa063c25c848d00a60ac428f84c3132a1d2c4cc85e90372347433686231b6a06840f785f9005619621f4c463094a018402e8a8714b6298c1f4855b15010b2e22084510595018621b8463063e0c9403084a50ce6004c5358a570cce2822030c061029a132221bc673086e10bc26a82471cf114c61fe84e3888a31ba26ac31f08c60c641c88a870ae6167a264cb7505b60722263c2e319cd12362468a62894b2a1c2b58a70891b0a3c53e44879c762372241c0130922123454a447d88ee13ba23ac01314ad118e2b78a8687d30c7c192853905b2355a1e6c3530662110c76a816a874f0fe46a44327808e2efc6d28cd68417067c105424b8016026c61740e1801612ac271400b84960384005430385e236a2005c00b0f0d0bbe0628e588317188472f4059888228ea027c3f908d100b60fa826104b1002e005859f08c5005e1aa844109fa3212008c3310605002e016800b04ca092c02780110d9e1bd400b83a703160c9c02c418b805a002c132848308ea027c27783011859016631285550c62330c0ba401194ce002e35a8011005a097c52e800a80231b3c1e6815b0016092c0c582ef0d9e1bd422084670cba33043d1849b0e75002e0168343009e120c23e84750022002c12f81f5074e13bc392805885df092c07082ef0316092a177c7a307d20bbc1f4824b088234f41af873a87d300b40278d42879b092c1fc84410aaa006c31842ef89fa1cea12ac36305dd0736228849a80370d7c70f4017805a013c23e801706ca097c0fa82f504a9005e00d80110016005c0e643a786ca097c68043a597aa306c11a8b6c864f02bc02784d50c610bbe1778db285bf15fc5e542ab85be0f340e98b30805b0c9c367800b08ea06bc016847d003600440058487002e062422e81cd19a6154418083e908fa121c2a883a7074a12946038bff17aa2fd402d81d30556304c262c56b18410fa65dd8bc907d201f476144a58022002c1f484a500fa3772252c4a508fa11d40f084dd17a10c9e18086cf001611d40d7802d064e0fcc125847d098a1374008800b00fa362a262c6f918e237ea257cdc3073110e61af861c81c7391c68b402d81c600b41c780110036002c00b8263039a0c9c07d8475035e0fcc125848309e21b3c21c84c7185110e637c87170dfa13b421ac4510d0100b619380e301f2004400d800b002e098c0e6830101e600b402783a70872340a016c48308ea13c400581af005a131c63043e796522fda071c32707e6092c1f3872101c637ea1f3c32707e6092c22084c714ce0f9c34d869d0b66187c23384530dae136428e43e7898e092c220847508fa137400581af0e1a10d41d483e6886b11f400884ae886303241f543e78afa39a419e86c687530d145d04327809e0e9c1d483e708ba1bac1d3804f07d602bc1d483e708b6092c2208e6306c21e8a06bc32701ad0fa638b870f0a7e1c1a1e6cc3f03ae319a17ac2f519f1070e5a481c316990eb61a18e0484a3375471e404f8d9e013a0e1c3c916a500b601686c281af004c112404f8e6a11f4241850d09ee013c2b5824b01ae062c60840d781ae0e9c1d480c907d2113412885711b25013e125804f0386062a128c24b08821b8a0e1c73507520e9c241847d0a1a03241f4844d0496110406b84f709921192027c3cd090611f42868735045e0e9c1d6859f0ab615942b78251009e315c6548ca1191a131402d8d6f0562070c31e404f845e0e9c1d28d7f009e325c6518c8b18aa123c15881db1b8e35a40de425188fa120c286824b08821cd406b84f7074e0ea412883e9089a132423040599a9e0892027c431074a316c6258c5318b2147c2988b8b086a0aac0278059165e051c5d5443588ea002c0f08c41086a2f02218c22f08ea002c21881d703b62f04632843584be) (ReplayFast.packedGroup 6 0x6fa102c1a31a42305a0c6c4a9182e06341028db916b506362628c1303ae2e2401781b3031a178466881bf07be0bb61f083a485b7054c58e42b38a26303a036c4b909662f5460d806d0d1d09fe68f8bc880e701cc60d425387c2301a0b9c3df1835046e2898c1a81c3111c08d840a81af06140c1842302e5004672c836b04c2396c0fa8253038a09fc1598a5d06520d0c070802d01ae13dc00888a311fa210c709890f0e26243c1b0845902560b6c29c858b0d4a174467e890a80230c64709836b04c2396c0fa8253038a0acc070884504c20dac72d81f504a600b406b81c504fe13dc1928353055a1c4c71e867f0d5618ac2e786210bbe1bfc3818593053600440ba807f021200a417680510b810c961b5826103ea094c01680d7120238ec48d431986d6098472d81f504a6071415980e1005a035c415889f06d600b427b8e1311520d54315858908aa2292159c26114bd09fe1b5831304fa09fc03b82b281af0d1c06b430786663b4a162c1e51b6d070617981c08573004c6de4075868216aa018c03100e90ad62e58de885630d0c506428985e6184a124c013151d08de0098a92846b004c54b4203866a0a220dbc2050405063e0c781b684670c1c11b423186ae0b120e0c36b08010116690804482930cb40a441a9865a39220d0c33d1cc10606179831882f3004c6d84147893e06a2085c19b064903ce64a862081b318cc23240578332066c2b983690651006609582731af5003e1a88377045e015c0078a6f03322a1c542819b06522f9c0ca8bcb06ee11fc23b848904d6002c1a5874f0d960a4c252400f832e2f5c0ca8bcb150a2a1c242847f0332003c00c819b00ae0ca406c8c1d0a1a116c7298597028a09245ce86d501e6115c3ca40f38666349c3108cc5032e2f5c541835102fa08c430a82b50e0903660cb8bd7090a11dc0078015046a2f9c5b780d901e63044288849d1831015e0a7822f028e003c00c80570c5a0dd41b786e10eba1df40a2868a80af065c5eb8147029e08d45b784fd04662a0c1a6800f00320ccc1478d270c42188c66286151992015c5ce817903021bcc1b7814480af0ccc0a3819717ae12fc0ca8bcb00ae0ad408581c10bd217ac68e864505723084158828504ea11b42908b7b03410ae629185448563051c27b848508ee157c2778ec68493075c0e9855f1829053e0cb814f17ae11fc0078019091209241b8836b028a15445ce8c2105721d9c20883c51811092614786fa829f0dcc1ba836f0e621b6c0078019028a1a2c39f414784923074188814f071218440a3414f8492065c5e9859f06de163460d876105620ae45f9814f1731092615b82490b1e167a15bc48508fe0da46bb4249890a11fc5f382490a1a0da4133848508fe0924286859118420dbc1b48195069a0c440cc847d045609b40ca8bcb032e2f5c54180f501de2c7c5b781d5056d184624284770c210ade38486fb0e0a08c415b83331ac6349a340c3c507d515b60cb81950ada356233dc4fd036a318a336ccf317a9037e198835308a6168c1bf80df1da1199e19683a68a3300240078019002a0fe428c463186aa2cf22e5c5cb0e9a0b9c3a4462d8e6613f43c1460387f2387a2ffc3110332065423e822b01ea1c2c272c197032a13942b684d288fb121423e4293867e11046ce8293082515861a18559832e06640cd8a5917ae296c6df44c38dee0cfc2208199032a0d0c37d825f04462c8c04584e70d2d11be296852b08dd10e632f8a8c883f06640cd8a7714f20ca21c3c3531a1d0cae5dc837c85ab11442c442c383da13f420f42958ac2286a12cc4410825051e19582950622066c0ca82fd05460a840a382c3032e0abc2a98398828f044429482fd028e04946f6856305aa0962157c387055e130c5d642af85720abc61f438798d60abc5d842c386560a541b187050622065c0cd819505fa0a8c33d82aa852b0cac1b283690c060a54396871905861bda14ac60306560d941b482950eb61d1c2ac8714852b0cf4301843906560d941c3872f0df61d0c139819f05ca0a5430e43878c0617fc161c1b50656065c6248387058517fe301832b06ce1b542ff8700858710e4195836506d2121423f850d0585180e21c832b06c6065c0ca871f0e921c140cf8c3318620e1c2b182aa8587121423b84f10c060b0c27e8c870ac6320a30ec44118e915660cb8195036a067c61144399bda0cac1b2836906ce121423f84771af213c421c86d90de6180c36d44398e46121423b84f108fe0cac6bc855906ca0da421c875b0c061cba21cc33d08a60564195836506c60da41a6852f0c3a1cf43b182730871187619e87710e8e09cc02a81ed1ac11566195836506c60da41b3872b0f5a1bc43b587430bfe1d52195ca5f06550e2e276872286570cac0cc819b07162974194438b871637b2195c62d07220cac1a083450c621c7416183990d8a065c0cd81950b3a1564395872d05b21c7c1ad845108921874352865f0c7b162431bc51108cd0b0e0cb8195058518c6276862d890a11dc2788be08c4b13b439540a5890a11dc0cc8195014a13bc11544e5976e13945e881d517850a3e23f8477032e06545e58bd703ae137460a428d97962fdc146828e8c3b1744664824f1a3118462778b228c0713f42768c7c8bf313b436c45cd89da1b12147c28f05a9172e17282e90eb914062f985ca84b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2402940cd80120baa065c009049502e600482a8807b002401e4037801200da052c00908c5028e004822c80fb002421b407780120702039c00907d101b600483e280d700241e3406780120352030c0090199017e00480ca80b700240c04057801207ba024c00900ed011e0048060803b0074004c70b0012011c2b68009032e1c2c0ca8049055501360b6816f0622012e2118186808f0a3c385403386be3332005c3f51bf500263858009090a11dc0cb828f0096002c132838d071213c41c58a7300b633da005c009006603d4005804d008d002e147804b0016011e004803301e2099c023859f051d002e2cf80090bfe066c23f8477091215cc00580090bfe065c0ca8057056a15ac3034057832e066c757404d8332065418b8526809715bc147404988fe11dc26e4047832e06641b98b0680770d7c301403986be1104301401587f237ea007c4411a223852004c009001e167c0048777002a00e400786b10d96029428c87990e160d1c2d184e50e9e1b9c03782e90d1202bc0744039801209b400a834b02b6003c004859f0ae60dcc67b400f802a0024358803905020fe41478709051e06545e58a87150a065c5eb847f08ee12240cd86cb001e053c67b82130016087c5ae874f1832068c14682930bc20b841a78cd1070206f431384b9097e37d201cc009002a056c1a58777001e053c13d401584de002601c8343001200541a280a3071a1ac43b78b5c8073012c02f848508fe013402b850d00721c5437d84fd083d00e6026804b00be33dc02380570076121423f850d032e012401c879f09fa1cda024c38f009100ee36d86f30daa0c0401d405f809a011c025805f071e2a1202fc15d0daa1b6c1ca803b0b3a1bca026c047090a11dc12f84f1009a05742fc8a72809b11dc242825f09e2011c025819719ee0c04026805b09da062436c405b84922aa40e98ac8809b062436a40478096121423b804d045e097c278804719ee2a1c1c7855908ea29d453184ed03a61bda023c19502b629cc2e684ed0c4a15645428a5509860e3c023404d82ee012c358848508fe11dc244830d0e6e02cc5188a3319ed012e2448477090a0d9c23f8365061a0da41b182b7070a0e2435884af009601340cb86df0daa19ec36d404d8ac2013405984fd170101360ca86fb17ee074c5e5404b832e1dc437987470e2a02cc0da8b768093065c0ae8cf7085e2ac411a818703aa052a023c1d314c100ee242847f032e06542c0850d09fa00e467b8acb1556074c5484039846e2b340e98aac8067065c0ca84e505bd00be22084fe804f243445181ab1205009626c807107ad008e16982cf06510086028807f0171000e0108bff098a304c00183c907a20f4c6038c0f163a008c5f2867300be19b2011c4c5182600845ff800307a62c741e88c0f0792301c0118bc900be2f92011c02517ea000c0108bff098a304c1e88c0f0792301c01983d3163a05340a88b9b1712341c2f08cd11b5a008a012c4c5182600845ff800307a60b6a002c3b1030d000e0178b1d004e2a0453f84c518262f940f28bf503ba2f540f18bc9000a305c2878c21183600941238e070006388c16382c90b7212f2002c4ab043638d40d6800500060a7414c81cf1a3611e40ff806b0391009e0108bff098a304c2478047180e009c26d806d17c9009e0238c0700422ffc0178b1d004e131460986790b7a00e401d8c0e807313146098047180e00e460b83df0a1e306a01cc03916b608845f24039898a304c0108bff005e2c7433b8d090cf216f40238c070ce2366c01c8c0e808f00845ff802f163a13145878c128077012c5b683e5023500e61f08b6c8067131460984b302e500be0a88b89005e00cc60384c5182600845ff8e4b0cee34241d78c1f0aca3082017c4c5182600bc5e481e102a62fd2017c02f17aa2f942ca84c51826125c0334033804600be0178bc90066305c73a8be4806700bc5e48039098a304c0108bff0a2a2f94607805f01f6301c03e80331a1201245ad82190a0d00ce02d86391b3100be2628c1303ae00bc33b80210cea2ffa017cd09004200cc5ff40258d1e2f92010cd3f098a304c0108bf5004a078413f4025804a301c0178b9b008e00845fa8be5098a304c5c4804d183e0b1410e8b1d17aa00ec24b84a300cf306c07d82b2809b0094603802117ea13146098b8907722c7468f83cf05ae16ec5e4402f805e011e2628c13092209fa017c025180e00845fa84c518262e24162814d1639009613f802117ea13146098b89005e07840128b1d0772307c0a68b9b043a2f5469284d71a6d0096023802117ea1314609867317aa06340124047898a304c25b84b9180e008e3398bd480432f942628c13004212dc0368c0680432f942628c13171229fc540802117aa054c58e804d00462f2402384b10b720ae40bc8bbd035e301c0338b5b04220f3c5b6848301ba01ca026c153163a131460981e3009a15a460f404d80422f542628c13009a0b6c1e78673180d01365c481a51a3a19dc2628ba5182500862628c131712347c5e481d7037e054c58e804d040a01045ad8569183e06942f085e50b7a00846cd8c0f16da0efc12942059a3e2f242628c1303ae06fc2488b89040a307c34281a4840b12b41dd41bf9a3e2f2416d818d898a304c0eb81b3009a0f3c1ea8c07181e063402083df16b608142f08cd105da) (ReplayFast.packedGroup 6 0x275470a899a8143028400e405f8666093c72f400586e207d41a581c1000a060c02f80a3085a332a002c139023e00120a4c2c10d4d0216004822080df02141bb806e810b27d4042806f05662072042c18913ea01bc40e82b3045a01bc40e808508820ccc1584085810a01bc22f863b19a604ac0ea8581103a0aa443286d110f621bc693835107f205243138259005e147c2d9849309d208d20eac37500d607061a582d0810b02142cf8e82810b01bc31d8689010a0dd417f81c110ca0d4412c852903a90ad6462852f11d10ace220833307f2382447142b187f218c44fb42a9903a160419983f91306349c1a886210c46189c12c802f1b3a1e4c4d286090ba2093c2d9849309d2045c14581130a56164c04682350526112c4df4293831e0af211ac23509f612d428d41c185fe0a4c02c899103820d3c77f897083830ccc017837f09ce070431142939a4e0d44311802f09ce070212dc30119f109366c486588493073467d8e1483af026421280a50146043a037c1d700de275a10ec25f092901be40e806f01760a044d6859d140208744ae8e7109da225c1a289fb0a5e247427a819f178e096c5e2421d86020d941a1825f1c0a1b4c4778309112d03ae2fa824880df0624037881d05260fe40c484411c4e310c233865f0ba20874445406f903a0fe41498301068a19846218441103a119c32f86631992171c037805512ae385449a406f824a38dc126808b0a0e029c13b80eb00de2d2a149c44106020d941a1825f05623814369859d18860a4c14ecb690cbe15da149c83b040a22620fcc5d1184d015e1a3815d04ee04fc1b68e5903f202e402b4217860216746c842118422085c19441d783ae275a0f7c367051e01aa0ebc81d05260a740eb81ef1a26260a0f7c1ef11dd075e50081d711e10a762ce828113060f044714293852611cc14c826917c10a66276895085270d9c180881d06861db42ce89f700d60a3c0fd898306be13f44fa83f91a790a3e09180a11c7d01062228e8080430104010428d808211ba08ec0410239063e020818e84ff01042d240018082000213dc0410b59094e02085a08497010432042498082190a123c0410cd508de02085a8846b01042a1422d88e609ac7458950810f0154043869c8443154c746421f8cbe19a41278d0a843b39ec4a8421b86be34aa109c4530029037e06f83cc840b0fe453d41e98bde07a20ffc2771ae107be45e803911e1075e1e0899083ab3b9c03540758b3a01d20e4ce41039201a44f341d399d2337c1bc40858a9e38dc04280a2839f16746f6404b8a9e337471b8125084a0264051804b0636043c052406d88b601b20e0c5d10b26022c1a382ff04da0c82036c5970a8e01b20dfc2ff1ded06f61aa8cbb093506be3118d26834b0d446a4419b80a202d40b5c5d102d506061a984411a1d05ae020833f08920a6c0b58109005236ba029c361065a014c1bf411b862219fa032c5db0d4a354c1c1853902560952026c0cb059901060c087a1009a019408d80410f36110c0ab83a307421e5c3bc844f0c3219742338d2707f21ce436486b2809b1884020879b0886055c1d183a10c32113c032811b0f361dfc086804d0d6d046e08d80658f36010422183a30742055c5cf844f00c9046e020879b0886055c0d2811b0cbe066c23341a5834a1e6a032c0650ddd0696227879683371e6c53383f90d650196020879b088601920c0c79b08a2010422183a30742055c5cf41798a5215fa0a9c3310266115c2d7415186660d54228814388820e9a020c0410f2d013e1a58dee809b0134377804f0cbe19a466485b700aa349c3938cdb0e81021e30f804e80cb0e8c1d0815908a62e7a026c45303490106366804d00821e6c35981430ef2113c1d183a106662e7c18583a680831e6c0bc86b302860fe422783a3074201040a886e880832d542118e3f073a0e7c0438367199601940958139010a054c00e804115ae0f845694179824a05e40918143073a0e8c1d0844f173e0ed4532417983021e920a8c1590cad050e220879a828304ec0a080ca809b066c026843d0832106c2208cdd02a10136026811f024604441ce83a302861024323864d037a04940bc818183021d5a0bcc125023e048c088839f091604ac0d780d7817a035a0a1c7a50dda02f40a186890eca1e9c29f8178809b1e443cd844f07460e7c0de8e37037e193c20a812b009a060436e41bf873a0e8c32484070a5e1d420dec09b012a1ba405185548337115c0de8cdd087a066c3cd41bd88ae05640d281518f4a05443ab40bd818202f20a1ce59028602f605e801c835f0e8c37684e30db906960ac81a4835b0d9c03541a587420e8c2208b9e83070dc402f8182830311140c04151873a0e8c1d084450a5e05420a1c0c10285066e1d183a102b22e7a0ccc6370af905e622783a3073e0afc0bc85b1061639320cbc59f0501021e1b3804b16a901d603a808682f30e8c1cf817882a70e8c1cf8152832b111427f418d86ea01aa0c0c39d074638542978d6682f3046c6dd4173825615520b7c11f0149054e08d864f082905466f0842080af09dc1798cf100ae36ca0a7c35503da0cbc280414b8296327c1e58ca682970f4c1e78c9882370e841d1861681eb0cfc19140e988a2114c47640dd9682076462440d58aea268a029c6290c3e1884660835508a2110431e802e8013)) (q (ReplayFast.packedGroup 6 0xfd469d410b80de113c17f8443031a0fe4233865f199206b470d8ee680fb0bfc0c681ad1dce14a46f281cc8077017401d881307f2032c17f84431ce2252c4f1846719b2197a01dc1bf00de015c065803b100a073429f86a70b621a94664806f068e0bfc66a880f0a52105c773812b021601f20dfc0cb00761f7c35181cc8077110c01d40cb81960d9c72182fb031a06b42b28ee6831b0d9c1348cbc82e70d9c72182fb19ba012c21183bb176904f629481288197032c43f407d854a048403e40cb93b604946fe842319a6278c590806f009602e42cf826b08e632042bb85c2817319746608a0b1361029627682a880bb02e44b2818d021a063405c805d10da0136063845d14de15541888139027a032c0268221014901760df89a8809f013c6ec81c1023e109c02e40bf94de0c742aa8a89017e0ee205cc0b9031a00f4169810d065e219442f886310d214fc50586a70b6205cc20b432f85fe0ddc2cf8a6f034e0c6c188847318320a646b88438864733fc02a42d386da09dc1788a128173063408680b8840f0cbc10341a7868e29bc024831b034d06fe22882d28173063405c803d99ba38dc04d8095007902e60c6844114de0c4418d8d270c52187c68a888f1a4e188c17f8d70810b14fc5058651082d01b6344837505fe01b403580b91dce06fc29980848253376c094810a8567110c1aa8cb4831b063403787fd07f2069402c8d4b12d60d3c2258960834b0fe41a88d4a831b0bfc0c680570096069415983c90f660ccc1bf83230c450f260258d270c461edc191c34706ee09b40fc41a586661104037844f06ee0fe41d3832308ce06941a784e70cbe217c1368c34878f110c19883a6831b06341e38441154a0f243ec82b31a1d0f260c68aa5078e0fe4037844f1a9600541a78924878f0ccc1a884411a1e01bc22783a70fc106361bb8bde824f2dfc4b0406d86ea01b40df812703190efe4128a0b100d0eee2b282878ba638da142c45106a20cbc6a342339982282c4de420d889e01ba0dbc33506ba06da0f1cc2b041107861b7854d05f2077e09d8e2883370d4c69386210c4633140be819b02f507761a981db8892343a0dbc1ed09da035c14281b704190406057823281af38bc14385790411030648b80c101ae09944a940c1840211cc75d80d704c6076c4d382011d7611cc0cf8c3d071e15ac060810083b72e9c6e780431ba20e3c05e41a9987a0e3c61b4185836a06a205ec0bd030a076c0f28b32830b317c0ec8b50820304040c281df03c22d420c2cb4503c63242080cc371876079459340c181e203ec08040bd99222d140ee8c4e814703240398256807b028c2128423030e061418d80c1017a00f408743b980f6028a069c0d302a90ece10d86a48763264c4e781b512410426084811900410e8622c8e1c86fb012403d83a0831726ec09989ec81e703cc1be40d793b20ccc06b88e503160ec44fc418b81ae043447240d793b20ccc1d983b913f2167c22c818b13820eec4d38ac5068e22340de80d713090eee0c589c1077626141308be6831727640c589a7158a0d1c13b82f1111a35c4311848c8317276419983bf130a245c174818a877f11644ec833303790ee61d989d9077227041df89a7158a0d1c44683c701af098406b832a878f0ecc1dc89c113b226146938621198a30344fa43bf87660ee44e083bb1c2626121ddc9d90d2a27c21dcc9d906a60ccc1dc89a7158a0d1c13b82f1111a35c427043b993b20d4c73743b785e205921d9c9d906a6254c687844513e10ec611f89c113ea0e9406bc2e7122d031613081f50189017604f80bd01ae04f402e43af81860072024ca6f0aaa0c7409c813d0146012405f43a586aa31421d1c27305c63a5a1d0c555018e04e409e804901f9031617780c483ef0dbc2cd41f180f200720b2c27702c9063e19f8273022614ac148852d0be60aec0f8818e832707dc05f41918322064c30a439f99f6126a1cec4fd04a1080e10186228657397447f4243865630320c5c2430315053e1718273029d0e5e1718152823b042408e439584861884246438b80aa249a1c4c3f90fdd0e1627680551b12082a0ccc4510b9e17442eb8cc10cbe1a7c0cc8e3c86e334b42658ecb05110cae2ef86ab1d2503161b880c483ff0bcc0ff432989ee3392062c0c50cfa1412192c3a710350c8602a8cc9059d0c663298054862f0dac6b6430d86222da2185c1570baa326a176c26517410bae22082c4858f110422982c708c902261fa88da80bb0174044415386b2054a026c007009905be091816e804b0fdc01242b186a60ac2066c36b019900c624c803085c30cc419542df86a616ba16dc3f513d50b5e1fa897a85a70cc40de42d186a20d543fa42cf88a6357a166c3f513a10b262218860858f379c334422199960c74110847a83f333240fc40dd81ba31b20fccdf903f10b1627e8582858315ac25342bf856e0732112cd1f076e089215ecd8d04510ae6662865d0cdd088e11484ab0445022600e8099011108c60da8230856f2cd435542b3869e0d443f542b186aa0d3c46842a987f210d202fc65f0cd216dc02f425984b20aa41e485e6855330141e98b1884b32fe45fe83cf162d08d619f8630845b114c1cb4045876601120e1c5650ade0a920a5c14b03850886213808881430cb42634099813202820eace1507f234420c1c65f1992) (q (ReplayFast.packedGroup 6 0xd742ec82c51285009e33983f0804b004c5c140078312001c0128027014e337407a88b10632031c23483f301920512063c441018d03d605380db0312001c07a40a7814e062400380250882009c0ce806f089e0574281812908cd057632f8669199216dc2c2834f02b906763de88ab07f20d3c6a588b4814f06240038025014e06720f3c45111cd067645687c3041a0052084c82702a902ae4eb80ab136e02e61ac85d881572e4c05c85031365001e0128007004e02ac66e843d070d02ae4a8893d06a6049a013c1250692056c13b836b00ee15fa003c189004a0bfc09283491e0202ac7108e370212025404d81e704f2034403c81550256001c0138ddf121102ae0128f0101561984037819d08a6119432e8cc5181a26c20cec3730ae60bfc092834902b609dc066857f19e20672055c02503123c04229806f0156029c18c81a78a06119c1fc880e815700940378189014e252c1b0894d1726083c29c80ab1275029e17f81251c7e141c05381650d222d2a08ec2f1021103d64698e210f8902ae0958302804b03d401281891161009607a8855004a11041178283023a015e1a9833f08a6056423282f7041e197c2e883c30156015a08ec33f08a603d4012844108ca197c2e88cc902d215ec0888529023a38844a2411d8d5e1f7c08e85dd0fb903d60c480cb088206fc22788e28197110419040c78562343a012c0c7004a114c22084650cba331406d80f50196216c1b0894d070614e40958303109e04cc03740cb88a6119432e8cc501b601bc6068e89019503d6063802508a61104232865f0cba036c17f80df034e01bc07a8277077a0dac33f894a81eb114c232865d198a303432f8cc912860fe407a8cd5067e124c04141a7804a037c06384530882119432e8cc501b601bc6068e271d1224ea063c213004b036c0c48025034e20b2012c4411ce2062445983f908d2197c33185d1199218fc14d80c7080a227401288ae83df2a342818856828b142c67240c799aa31d4416406982660b7a003c145000e01a406340079b162d8403481450c6a001c6d341d9829a18ea041c15908ca1974662865f06c232144a6817507060f0c26f84bb0a7610341258b9f010618120d6c441067e06b20d0c56f0529067629981fc80ef279403b415d80aa22aa017c065003600bc471819d00de099465e836902ba110422981bb057e27da0cec01b00ca00bc47182fb06822544220818d033a022c71b888a833b0cec0f6835d02b233a4349869b0d3a18542fd85c504e206840ce8168837f0c6423241bb858a223a0d6c19902d106ae03d81f0834f021c3d8418d83da093402a415d958a01ba017c0650036238c01789d71cd6222a017c35d00de275c5628299005d05062208305101902d6276833d07390146221835d08a6083c731846500a202d432f8cc919d205aa094c3f90f8d01964b2803b803604a40a0815d06820bfc220898708a200ec562826510c207e46af403b9172261c220834100de063401d81ff00c900ee5c9803b0fd506360378b9306c2083c7318c85129a04ac05784f70a72095442f8cdd07f633920aec8b902ba114c15b818d1c7a249c19f81a70a220b2a0d3c4531bf50636496800b12fd0576220818d19ba261c1b0815d07e6398c64280af06510636425886909da0cf4165415d88a61104233865f19920e2a0a0ccb1025104be1fc80328253006c45c866512e9049e1838c0c823b0d64229844108ca083c731865f025e17440b5807f0b25042613b8349024a38dc0a080d281cf209c14440ab88860d4c229865d0cbe33142e8846b02fa32cc0848b2480bb3374214812502b60bec1a0836304ee0ea41088b8280af014408e8168806704cc0d5401b80ba006c019801b00ba015c4b187e912ce113c05583430252217422180e712d60fe4233865d1982282c09341298036017402b896303de02ae02e801b00ae1fa449180ab10ba0c8c72b40ab8036017402b806d12c5015e4ba806f0c1e063402b87ef0077110422783f908ce19746608987141625b2019ca6712e9006e00d8a670251006e01d805d003600cc3fc834301ce00ec019805d0ff21f3c40e880301561a9c354860b0c020d9c22e8b7f030e332c3fb812b015e14fc1184033803600ec02e803313360d0c073c59d0f5102960dd823a806700ec01c89a8803700ec02e801b0ff21f6c0f6803308be112c34487f7015e0d5c02a86930bfa08f427b859d073500ce01d801b00ba1fe440e844f06ce1f6c0f6880309fa1a0c019401b8036017401d80a5042e24bc435844307f23bec07340a5803600ec02e86611335006e094803b00de113c03680a507f2006a052c84d014a21ca00dc4431caa006c49c406d860209a40364129807601744cd410b802a2132072cc7519aa2132055c1cd100501b61b386d2807700ec1ba8a6f015601b401d40ab8076183c01d805d04d62a940e88129154a0bfc34480af00de113c5e68bd9021602ac0da81d9100a039449d412985fe0dd43448129061e002629a80090d79042e42888811106015432985028197021c42740c79aa2134a055c7d3002a23d201dc05d0076299c4ed89e305fe00f40ae80c708ba29bc2aa81a706360c4418f813901960fcc05f850901560f741f684c1075610ea065cb2100fb2cb40e6403b80ba032c17f803b00de113c03e810b031a06b477385291032) (ReplayFast.packedGroup 6 0x92449340158016003c09f866112a9003e0058133002a38ec0058133002a114c00783f510a500562298007109a0ae419f871b02b210fc09f80150fb60f041fc806508ce37ac32f84e90ba233242c9816901ca023c046811508062e7c02a8e27127101560ba83db016209ea00ac0070e3604fc06d8015127216746f6826300a2019200ac453056e0ae419f843f035a126c0cc81750706045408c80210b25002e02a806d001604fc055866101d2005202ac06d001604fc055866101d202e400387c70ffe1104330882506c20cd41a284ed00aa02d412886930d361fc427b8cc10bf60d942c387d50a72067c1c28209011607ac681816d019e108c213811f0246019c04a85b4801702e4069813f0cc201b4003800b010e198421f8c390991002e0438c3900161fea069c0d3017203d2069c0b9000e01bc22785030cbe33240708d0501a5038608587b481970c0471c40b9827e02ac220813301720d14330830113ee38e405a89828173001c09f80cb08820d1405c8661060227cc71c80b5130102e609f866107fa114c0ac813f01720ea413180e106c23854298800f0d2604441f98cc10c322d5471f82d507b2108c0778ef281c30cd42768987123214bc0f6819f03c502e609f8345060238e405c896d016a270a065c441068a198418089a91c7202d403240ab819601b400380ab02ca015434c864b00161074227883b11d20ad40704165890e20da055c8c5015623020aec3fb0d01053e227845311a904fe003813f133605264eb8143818e275209fc007027e24c40a1845309a2253a0a1c06d027e22c206cc45101b104fe0c0813380da001c0994139818e1f1a099c8e31186031c47040d986aa0362080c8bb1c2a0192073ce1510f102b6003893081370cb4279406985c601a204ac2f916ce0dac0ef801c810b0fe4221823480eb0b94346406d810a01b422580ad012a01bc04d81890672113c22080751302206c4de89d506ae0e9a056c18900360254037844f015a0214036809500ea18ec225845f06ea062474d81390d12018413584730b86048c6228c81171a07640d0855b0aca2cfc6348c1707de31fa036c189012a0214036809500de039c0c489f31302006c5bf8101128e028449f410188820a144ea40e781ce062426a801a81cf0254037844f0312208400d80ad87f2003a04ac04d010b021410680e70202062404a80ad128e24a4225859d03a224fc5eb81b511ed02b604280e70202062400d8095015a34140738101031202544408863089616740e888791626211a056c7e30f72203c19a8157089602b440340958312006c1968101010a01bc22780950fc6215c4948443023b0d441d34095889e0254682801b065a218c1a88142812b110404a87f08203062400d808501eb031c03740e78266047404280e70312006c07a810113e601bc1b3845d030e04ac5bf813f127e09cc5058d7b049e1a9209fce570466173a080c01b066e110c4f08977128e278c1af81ed1cae0c2c2e7827104e633044d98587027e0db417c8dd281eb062400d813302ae047404287f1103a03d43f140e78266110c08e8085066201bc227814901ce04041aa8d468203256c65b898c81cf052400d81330662055c08e80850fe20b443f18d2703da039c3108615027e0db472c82f90bfa04020a4c133023a001c0a4814f056624cc0508d23127d053e221895b196a0d3c69189c8829304740428007104a1ffc0508d23100d04ce444811d823a062471d801a823b062400d84d51132031e2678502810b043411f811d0312021453381570036031c4fe89c512ae26240a789dc818f055c09980c713c104ce4f989bd0143282c65c80a0823b062400d8085112a08fc43c889114161ab42db80a1026502160c4801b023a33f42e886230cbe0214281801b087e0524669844d08c905260508d2712e104765338189087e08fc08e888a818f062411f89771366031c586413394ce2202094c2e30749021653389d713b608fc2aa812b010a26c208ec09b089e1554095888f023a17dc32e846107e602fc0458085109e217c43a8841033e081a08eccc11416073442f40ad84e6112c4038689015e16746f680ad1b2e13dc6e487f081eb2dfc073c825100e0ecc1df40d399d21f6a063c947043626ca055c44f0015029e0a48a0a8137062400d40078882001a04ac3511a1d001e04a8283000e04a40174095812a0a0c003801b116102560738f01012a029c07a4095812a029c14180e7024a0d24003803b06ba00bc2278305041e1194099865f0cd233242db8d2701360474055409b900a05e430e4095812a029c141800700760d74017820f02560a240634095814e0a0c07381250692001c01d835d05fe0c14107812b02ba38dc06980950136042413c81f082bb1f9c02c87de814f0a0c0738125000e00ec17f86611c7e022c0b2818d014d04a622781be81cf110407340f58506001c01d835d005e113c1078465025604cc33482890b6e349c4d840e78506001c017844f08ca197c66480550506001c01d835d01ea039c09441458b3a0dc2094c0f502520a0c003803b06ba0bfc017844f08ca268432f865d04ee21444a5811b823607fa094c28305fe001c01781ef06c60d0413b865d0cbe19fc0ff885a81eb029c1418007007600bc65880c786ba113c1078465026619a46f3893a814f0a0c003802f0076)))) (q (q (ReplayFast.packedGroup 6 0x2a002c01b004a00e401980190016001403e802f08820d541fc8a290a7e2332017c0530032002c0fa834b005e056c01d4053806601f4220844f019500ee09282f11706004c18b40338032002c002803311a500e6012801900160014035402580361104012805900fa00945c9800b003200e41fc8a7b136100e6012807d06c2113c00c800b03ea036c1b583f908ce08b469e865d015e13dc6e281c5038e0572012c07d004a04bc00789c2804b00e400c800b0696056c007803b1352049430d82f1004900ee1a9807d089e199a01cc019001e276c019c25b0015006e00a807d006600640ad800b000a096c00d80590ff21f0c02d8b931009006e00c800b000a006c019807d00a604e200dc06d00f9006601d80c514ce01bc0448039059202fc062801908a200ec00d83f908ce19746608a0b16fe25bc71d885e803300ec533836708ba00e400d806f16fe1f340c387eb05ca0062062c0bf0112031401c82c908a200e401d801b12ea032e1aa8666818b02fc01c801500b21fb2044c089007500e601c80c50076299c5bf806f007603140e4801b0602031c4038e450fa903160628039807202fa062c03b00360ce405f801508a206f440640bf8076006c00a806f0137031c04d40b9801e223a04dc00f13e500ee00a803a813301bc22787b10f8e140c06382b70cbe1efc505834703fe1f02032ccc90ba20cfc2c98cd51cd20f0c046849301d500ee00780650076239c01c88b880d7003c47340658f8a00ee032803b078200ec175803280cb114c02b83c100ca0e24220833900de119c32f8cc90af615f42968083001e261a02bc81d0ffa031c40d40339042003e762800e805f0014461400f802a003c00d802f0066019403781a50f8900ce0078065058e00be00a8057001e006c469800f00ca015c0a0400f8066026403584410016336c1968057001e01bc227809b005e1fba035c057001e002c037844119b60cb4227806b10c204743db409980ae052202fc14300dd00ce00a806f00be3a24227844100660cb403580990f8a027404dc44101350276419834f074d026602f8e89089e1104019832d06a60e9c227832d00d2031c403405f8066113c220832d00d6017c3e280990137087c2bb4099823a20ba02fc44f08820cb41a983a7018e026402f8a8c813301ac3dc4033806601f600a806e8067005402b807d1d12234c220880d07f200cc4d8407d80ae110403e880c80d70054044806f089e01ac22080c711c20d4c196832480d700540358089801a002a03ec8d3060a25d2036c0c7101d01ae02b8441029e01ac0d3806e80d7015c141818280c30d5c0c740579c02002a028c3690b3a37fa006c057023e05bc028800d0131015e0e0806b06360d2c0b681d702e1014622e8123023e05bc0308220805f0d446a340158016003c1328301002a110c0288057005e0b3a02bc00f001609941a18057002a01441f9830107220d3405f810280af0144229800f0016099418080150886119c32f8057005f17441a183910636089c2c98d711a6200ba02bc05108a60054221800f00160994233865f0ba20d0c1808391069a08b4057810902ce03f2028c00f001609941a181cf0196381400a80d30016003c1328343039e032c7028089002a239c02886930d3a330430f849b1a8222ea028c443058a0402017c08b1859003e005805104c2384c0fa802f001e114c00a8443059a119c4ed865f061a02e2028c0db002a003c01789750eea0142017c00f00ae002c709822f08a6005422180db005e119c02c82da80af0054007806d01b6015c16b845307ea1e140cd40578b460052017c3530886030c02b400f801e234c007800b01360984017400f8016026c13080150886003c0868a6f047e155404e834d02560fcc06289e312ea01f44ed40a7836a029a062c33708862cec318844f1322247c0c289cc8137026c005837d11a5026e00580e11c260df40f3800b01c20df404480150192384c22184670cbe031404d83551a7a13dc186802c81c3002c1be88d300160df4017c01501c2113c01788e11c76230a070c8b916fa349a069c44f08a203a40178e3b1191031633485b70cbe00541278380817f02bc05f40c3866e197c1c98668817f114c221817d045a176c1f985d11d9a041204ec049013a02fa05cc4510886038a04dc7451191005e1968e16802b0054005834304ca005c023809f02da0a3c027c0fd023e019c1d740178016005413281cf002e11040dd401790c2002c00a8343019500560058015013e2b141a5816d0222005c069899a802f0054005809f069605b408f8dd9087a070402380170666019c00e80c301fe0fcc7044017802a002c04f834b02da0444562804f0172230a00ac87f01ca0054220809a802b031400a810d1071005600b823f0029005e4178017107d031600580c500b20382072c6650016003c41c40e19c2620fa069c9d50a62275a05cc8e10a62238a03ac27300e90056005804f001e222c00a888f141621da053c53f014d02c601e8172815b111414b40ab8026084204bc2ef05a502561a182ec811f114c1d0408780ca25a2036c201001500be141802e80770a0c01d4067812e064a02ac3570525005619686ad0b6e131c11f8876801f031400d400b801e002c4a7400f801e002c09980ad08a610fc0ea87e0801f002c007813f06020d1471c80ad002a) (ReplayFast.packedGroup 6 0xf7c5f9403f9a3a347c5dd803f1a422fc201fc1a31b722d5a016c00513b20046002802d00b6004443889ad118e265c2a581528023001402d802d199e004406d804b00be384c01f405f800a0ccc44b883d10fa115c034403f800a3aac01f82e3119e07744a0403f800a074c01f88b6809700b402d80db0096017400282011d56333c06d805f007e3a1412781ae807f11241998c2509420b8401f86210c4614ac29684e90bfa06442e8829b0226045c14586150102024c2df82530be2091c05b84fb0149017e0028e3b11d5016e002802d0022036c02d875310e226b4463845703ba066c49b8e13010d016e0028011005a030406d8e890096016c02ec0051119016e002845b03ee13dc7448ecf06de153417c8ccf01b6015c02d82e9049e188c69388fa80b711241008333184a1284170803f0c42188c04584e709d217f40c885d10536044c08b828b0c2a07ac040822901260c4c2df82d904a617c40d980b70475015e00288e4809700147678ccf00ae20f4433885909da012c0f683790406355202bc0051d9e112468788b712ba24ac3948052805b0434008c0050666016c00889af10e226b4463845503ba015c0de8937072a021a008c00500b608e419980c100220174224862b1a1e01ac064806d011e017c71e858709ee01f401683110a960caa03ec005128214fc4ae406d800a23bc47980a1119d01ae002823900d6023c02f81bd0b0e263c29f89728023001411c83330b3e0be40368897113620f422a81bd10ce03240798c9505d21884008858510b101b600282f904720ccc224862b1c76343c03680c906d601f4041895f14560042041c00501e60ba400888f880fb001447788f3116e11542c484f7005901b600282390892343c06d806b011e01b43d5819b132501b60028333037a262a035c00511de23cc67188be80bf00145008397139d01760028897113620f41d1887c80b70014199823f13ea27e44d381291381016600289a680af00144d688c71726265a029c4570335012e0ac81b6808700140cb402f800a26744ef80ad136900567018c2c80130024037400f800a010c4004009800a00bc00289a7002a0024007834506ca014c27a83010cc21b4c025800508e63aec00b819f19c206a2025c005067225044ac895f0a5e111402540538012096c00740158012003c1a282f509ea005400b8039800a067c75d84731789005e0028916802b001417a8952801f003c00c80090312001447280050672115c03489c0801f001400480331d12065a004c005002a002404387f3001b001405d4009800a005400b80090cc2003c0588997135626bc0068445141624dc352833d09da35ca007c0050cc2003c05d80050f9220245c98828801f00144008997118e26bc05984fd1c61002600b800f00720bfc66e843d0012006409e8333007600d4025c5490af5002617f804b0d120dd41878009050d00e60028015134d003e0028015002e003c017c0bb0065003e0028801118e2674199854b001d005e00a80170cc22dfc017805d076d00be0028801118e344c4d7401796fe001400a8017069204942bf8529017600144088823066611146f9857a802f001440088c7133a1afc7724015800a26140028015005e0ddc01c8197002e20a2021ce15104500e622580350d2a0092017c01500722dfc017803b14161a946648e15004900ee00289f8805f00144e7802f138d00e6002866113b100d600289c0802f00140508b7f1011005600a8017000a3b3c475852f088a178c17488a68067001440f40178672005400b800b06a60dfc3118cc91c2a260200bc005002a208c3f980051c2a1a7c2db80170fad0056002801511ae22fc33088eb11e600be70a8455073d005600a801b800a261200ac005002a02cc00c80251c2a1a4c6628c4d00362702012c00513e1006e002835d0166115c14083fd1c2a1a4c662817f0256006c08884e280370ea41808e3f02aa156c01a82dc803300144ec4015800a0ce440887f30f92115c3308823105214bc2228de30935003e1a88e671dc9002e22b8570800f010c002c0190312006c0058007000a00540178033001e021404c400f805e002c0038019043a00540078441003601f43e18025119500ce017800b000e006410e8005002a003c220807d089e20d43d88333013900be005800700320874002800f0882006c03e844f17260b3c664805910ea0cfc73484eb0105003e00c800b000e07d410e8347001e167c5428a87062d006e017800b000e006410e801500fa113c007859f150a2a1c30d801b0f96236415883c68037002c0038019043a0054007859f150a2a1c30d802f088201f400d82b101be049c405401b801601f400a8007003208740078813025e26da005c0150066006c00c800b0686097c01c8e0500760c24461403b803600cc00583430032097c01c8e05088200143da8205106100e603e844f00660064005825f0686110400d8005001e200c14e8872806700cc01c8057003602144cd4039803600143da815110d500ce03e844f0036001400c800f100621cc4cf80df078e23241a78d23133100be00280b8804b0d6c29f83f91451006e00a8005160a01bc22784650136006c196835501b20ba40618005018e211a00dc019000a2c14037844f08ca197c04d800b0cba33045058cc900be006c1a1825f16d2039a00dc01905ea)) (q (ReplayFast.packedGroup 6 0x2e84003803b1a26015a009cb7f005a000c0158017075a1674003806f006600c406a80c70026040201bc05d00760c2402b403186ce11740c3812b03122dfc001806f00660d0c0288e05000e00dc17280ff01ea13640184037806e136407f80a700d100de08f803101ea04bc0348273057601c40f4860c806313f403a8ce31d5a03fa015c0030055004e1fb84d9002500be0018008805b04a40018032804703841728301187d0086199833d017d007e06d80c30066024402e4013941613f4350400f94ce00640108351001e076c00f8003021a004c035400f8006008411f80c309da0ccc0268103021a02841618693001d00860c4801a803f000c092847301822f8200ec3531da63a1a009c01310aa007401e858106ee010c062401d916212341998459037a0d543108cc5198205ec70c812b0a72249c181807c8027004c00e844906aa007c01384fe803f123417982770c42046c311401380260076075807d1b29004e11f8355002601bc67184551c32162429d853d09f2249c179844902ae0ccc1aa837704de06e420984ff0c42188c29484e709d606442e882470536164c3178111011600c4153832717b5004e19983551975001e00d8007002e097c061800d00b2004c12f8038801f0cf42be8ce9088a026a003c01b04c6004c016802f04be031419e803f010e05840118037001e001c0c480d8800f006c017800704c6004c0118087005a058412f80c5067a00fc01b80cb02b2067c2ce806d06c2035c0f5845906ca1a4c34d869d198a33042fd85c51aa638f4105853909ee022c0ef8b67019e007402282450706007c04c81231c7d007e00f810b16ca0084089829a808b097472782dc807f021c08482e5019632c403680f3088a15f43498cc114162072003c02306ca38cc003403786ca0d0413b8077054500be016802304be1a1a016c26304be170a011c38f05fa001a009c30104be0494017812904be00b41c680371c5629cc5d38dd71ba2004c0588023017900de27a8ba71ba238ac01b80bd1ce2022201bce2b14e62e9c6eb8013004734341208022805f097c13185c3005a098c065808704be37045d38dd71ba238ac00980bd1a1a09040178c93171e0a44657402f94e60e34011c02302a900b6131802b801a00ca013c4ed116100560928cec8023299c0044003802a000c027802d068e000c1be8011002a027c01381f51c260324112859f0056085401b802f00b500de12b80dd09ee02bc05c80ad0486024a017c673006e052a013c003009e0df40088015013e036c100802f008a009c6978063006f051c73240278006027c0088017094e15ac06e400381822b141308011002a027c06d82010006167c0868045004e00bc12c803f0ce61ebc05280af017202ec05b8053011100be04e80e500be03a406980530095009e2b5800381820984008809f008a009c001821901de03e401783e7002d00be69784cd15160fac26e8e531b05009e60a8bf7163e30040f283d30109000e06082830022027c5b1855d17ee2c7c001865b17ae0d1c2cc822b0ace0c52008c0670356041c03d804700f2005404f801103c209f409d859f076a009c016802b055a0d1c01b82a5042a159c2ab8bb318e631ec16e8c89026e34bc63b402780f2030407d80f1090233ac6778b708023019c0d5815f00f6011c03c8015013e00440608347006e034415082a5015614a40fd834d08260062008c04700ce06ac03c8015009207d4064853706360c44013814d0902043c0088127022200ba013c0c903ea10ac21983ff004e11c411183c501ee33aa013c0c9014601cc013404980f601240238079002a027c03380db040200b474a8347006e0344152814d0aae0abc07e80e30206041408a8053023100565338057012a00d41328343013e0e441b4801501262e4c0734015813e025413283431c72013c1c88369063a0894047834d002a3a846978e95039604442668063013a04cc694401584ca027c1cc82c104ca0d0c04f8391063a0c6c1cc8067035600542b18b630f3a0af200ac067035601ec03c809f04ca0d0c71c839907220c6c1b4831d0556048400a81b101da03dc2388d830d01048609081c2813f04fc17f8301005a013e0e08047013e0d2c027816c827f0bfc060413d86660dea09cc03505ce005a032c0650c3100160028ece826700140c5412f800a0ec2060c0050181035600280d4825300141404127800a152a092c0051d75047e0028bae823b00147554119800a272a08ac0050ed1042e00286b8821300144044105800a25ca081c00510f90406002899681ff00144dd40fd800a26d207ac005139d03ce002882281d700144ae40e9800a27b2073c00513e9039600288de81c7001446740e1800a231a06fc00511ad036600287c881a700144e940cb800a2002063c005135d031600287e4818700144a940bf800a252205dc0050e2102e6002891c816f001447d40b1800a23e2057c005114d02b60028906814b001448640a1800a226a04ec005110d026e0028892813300143dd4093800a2482044c0051091021e00287d6810b00144894083800a25e2040c00511e501b6002882880d700144af4069800a27ba02fc0050f19016e00289e8809700144be403f8bda19cc58a8bef07aa2fb42f6803f07c22daa01fcb61179e2c545f783d317d20f545f685ed009600fc2f4404b9746) (q (ReplayFast.packedGroup 4 0x1e06d8023000e08bc008859d00ae00ec689801a800300cc006806f0012017400c805900ae0e5c7388000803b00144828006802f015c5bf8034801f0624014400581820074178800f04ee000c0028885019a049401580170d3600b41e285b30a3a145c1f984f7086100160018125001e00740608097000a0654012400f8006030c00780c1003a00942228021045e006402b80b5028a00ea010c0070031007600e8021004e003c06f40278272000c0108025088a003c013811d0279008600e8019003a000c0bb8139004100760128003000e003c02b801d0186111405a803a805b136402d4021804204742e4802b824a0104012402984ce000c1364023825200ca00eccb10181002e00680588003112422b835302b20ccc00e837f1b9a13fc20986210c4613a466281910ba205ec2c98131025a01fc014800102d608dc13f800b03e618142f986170a4a0a2c13a4013805a000c019802b002e004c0188e010046001c1c7825f005e038c68980f4805f00bc070808105ca391427e829e805f06d40598d1300723b8a011c02f1c02004c01b80030062380400980330046038c07a8d130209008e00d8017000600cc01580130062380418081b5007a020401184fd1c0e2f8a01ec1b50166344c5bc803985ca031a018c02d0b3a000c01980130686) (ReplayFast.packedGroup 3 0x8033000600042398125006600145f0400180120004009805d000e0052004c0010026049423980db02c6007c054801d16bd000600480db0016020c0c480008017036c0008043045e2dfc0e8800901fa002c1418129014a049c00781b50ade30fa004c00d00b20ddc06d800102ee005c06d800900ba0cc41718ce70c46174466486210c120d3c139815700de33547348e710536164c0c885f309d2045c089808d002207cc2d38237051a04d42a08654802317442c9808d0536044c08b8cc919aa14b429584490c1209cc0ab805500c2103c2a0840d00c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20476 : (runProg 6 (evenMask 217) (s20476,get4 s20476 0) p20476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h76 h80 h84 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20476 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4833 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5856 u107 107) u112 112),Z1095,Z1095⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3540⟩,⟨⟨(R u1 Z200 1),(R Z5141 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1304,(R (R Z6344 u16 16) u80 80),Z1304,Z1304⟩,⟨(R u113 Z2515 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3829⟩,⟨⟨(R Z403 u80 80),(R Z5351 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z6688 u64 64),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,Z2828,(R Z4262 u84 84)⟩,⟨⟨Z767,(R (R (R Z5552 u38 38) u102 102) u106 106),Z767,Z767⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7169 u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z3211,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4875 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,Z6016,Z1137,Z1137⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3614⟩,⟨⟨Z290,(R Z5196 u84 84),Z290,Z290⟩,⟨Z1354,Z6416,Z1354,Z1354⟩,⟨(R u113 Z2550 113),Z7770,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3880⟩,⟨⟨(R u76 Z488 76),(R (R Z5411 u84 84) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2902 49),(R Z4332 u100 100)⟩,⟨⟨Z905,(R (R Z5611 u100 100) u107 107),Z905,Z905⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7309,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3317,(R (R Z4619 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5076 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,Z6200,Z1175,Z1175⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7570 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3665⟩,⟨⟨Z331,(R Z5237 u100 100),Z331,Z331⟩,⟨Z1384,Z6500,Z1384,Z1384⟩,(R u49 Z2589 49),(R Z4126 u84 84)⟩,⟨⟨(R u76 Z546 76),(R Z5449 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),(R (R Z6828 u24 24) u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z3019,(R Z4399 u107 107)⟩,⟨⟨Z960,(R (R (R Z5675 u38 38) u102 102) u112 112),Z960,Z960⟩,⟨Z1789,(R (R Z7403 u16 16) u80 80),Z1789,Z1789⟩,Z3385,Z4772⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5106 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1230,(R (R Z6306 u16 16) u80 80),Z1230,Z1230⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7626 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3760⟩,⟨⟨Z360,(R (R (R Z5278 u38 38) u102 102) u106 106),Z360,Z360⟩,⟨Z1413,Z6560,Z1413,Z1413⟩,(R u49 Z2688 49),Z4210⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5509,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 (R u108 Z3088 108) 124),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z1004,(R Z5737 u106 106),Z1004,Z1004⟩,⟨(R u103 Z2010 103),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3488,(R (R Z4804 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4844 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),(R (R Z5972 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2158 u44 44),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3572⟩,⟨⟨Z244,(R (R (R Z5158 u38 38) u102 102) u106 106),Z244,Z244⟩,⟨Z1316,Z6350,Z1316,Z1316⟩,⟨(R u113 Z2519 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩,⟨⟨(R u1 Z408 1),(R (R Z5363 u84 84) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z6737,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u103 Z2832 103),(R Z4270 u84 84)⟩,⟨⟨(R Z774 u80 80),(R (R Z5566 u106 106) u107 107),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1641,(R (R Z7200 u16 16) u80 80),Z1641,Z1641⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4897 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z6046,Z1145,Z1145⟩,⟨(R u109 Z2316 109),Z7496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3618⟩,⟨⟨(R Z297 u102 102),(R Z5207 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1358,Z6432,Z1358,Z1358⟩,⟨(R u113 Z2554 113),Z7806,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3884⟩,⟨⟨Z502,(R Z5424 u106 106),Z502,Z502⟩,⟨(R u93 Z1499 93),(R Z6805 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2946,(R Z4349 u112 112)⟩,⟨⟨Z927,(R (R Z5624 u38 38) u102 102),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7320 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3325,(R (R Z4676 u107 107) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5083 u84 84) u112 112),Z88,Z88⟩,⟨Z1183,(R Z6248 u24 24),Z1183,Z1183⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7577 u24 24) u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3708⟩,⟨⟨(R u103 Z336 103),Z5246,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1391,Z6516,Z1391,Z1391⟩,(R u113 Z2603 113),Z4136⟩,⟨⟨(R u76 Z594 76),(R Z5459 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1532 93),(R Z6847 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u124 Z3029 124),Z4422⟩,⟨⟨(R Z983 u84 84),(R Z5692 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,(R (R Z7409 u16 16) u80 80),Z1821,Z1821⟩,Z3397,(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z6312 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7638 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3764⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5292 u106 106) u107 107),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1424,Z6584,Z1424,Z1424⟩,(R u62 (R u56 Z2736 56) 62),(R (R Z4219 u38 38) u102 102)⟩,⟨⟨(R Z694 u16 16),(R Z5516 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 (R u108 Z3094 108) 124),(R Z4493 u112 112)⟩,⟨⟨(R Z1014 u24 24),(R (R (R (R Z5756 u38 38) u100 100) u102 102) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z2025 103),(R (R Z7434 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3500,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4854 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R Z5984 u24 24),Z1122,Z1122⟩,⟨Z2209,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2209,Z2209⟩,Z3582⟩,⟨⟨Z261,(R (R Z5172 u106 106) u107 107),Z261,Z261⟩,⟨Z1323,Z6386,Z1323,Z1323⟩,⟨(R u49 Z2526 49),Z7718,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3868⟩,⟨⟨Z459,(R (R (R (R Z5373 u38 38) u84 84) u100 100) u102 102),Z459,Z459⟩,⟨(R u93 Z1484 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u56 Z2843 56),(R (R Z4293 u84 84) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5576 u107 107),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1653 u80 80),(R (R Z7293 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z3255,(R (R (R Z4595 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5060,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z6110 u16 16) u80 80),Z1160,Z1160⟩,⟨(R u109 Z2321 109),(R Z7509 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3633⟩,⟨⟨Z305,(R (R Z5213 u38 38) u102 102),Z305,Z305⟩,⟨Z1369,(R Z6448 u64 64),Z1369,Z1369⟩,⟨(R u113 Z2558 113),(R Z7851 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨Z530,(R (R Z5434 u38 38) u102 102),Z530,Z530⟩,⟨(R u29 Z1503 29),Z6812,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2970 u60 60),Z4374⟩,⟨⟨(R Z933 u84 84),(R (R Z5654 u38 38) u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1737 u38 38),(R Z7341 u24 24),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3333,Z4751⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5091,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z6272,Z1193,Z1193⟩,⟨(R u45 Z2385 45),(R Z7587 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3719⟩,⟨⟨Z343,Z5257,Z343,Z343⟩,⟨Z1402,(R Z6532 u64 64),Z1402,Z1402⟩,(R u113 Z2614 113),(R Z4165 u107 107)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z5475 u38 38) u102 102) u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1555 29),Z6869,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z3051 u107 107),(R (R Z4435 u38 38) u102 102)⟩,⟨⟨Z988,(R (R (R Z5708 u38 38) u100 100) u102 102),Z988,Z988⟩,⟨Z1830,(R (R Z7417 u16 16) u80 80),Z1830,Z1830⟩,Z3452,(R Z4787 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z5122 u112 112),Z160,Z160⟩,⟨Z1254,(R (R Z6328 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u113 Z2506 113),(R Z7646 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773⟩,⟨⟨Z385,(R Z5302 u107 107),Z385,Z385⟩,⟨(R u76 Z1442 76),(R Z6600 u64 64),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R (R Z2782 u120 120) u126 126),(R Z4234 u112 112)⟩,⟨⟨(R Z720 u80 80),(R Z5526 u107 107),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z7082,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 (R u108 Z3098 108) 124),Z4510⟩,⟨⟨(R u29 Z1057 29),(R (R (R (R Z5797 u38 38) u102 102) u106 106) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2029 103),(R (R Z7439 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3517,(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4867 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z6000,Z1133,Z1133⟩,⟨(R u45 Z2297 45),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3594⟩,⟨⟨Z281,(R Z5182 u107 107),Z281,Z281⟩,⟨Z1335,(R Z6404 u24 24),Z1335,Z1335⟩,⟨(R u49 Z2530 49),(R Z7740 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3876⟩,⟨⟨Z477,(R (R (R Z5389 u38 38) u84 84) u102 102),Z477,Z477⟩,⟨(R u93 Z1488 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4314⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5597,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1657 u80 80),(R (R Z7303 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z3261,(R (R (R Z4602 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5064 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),(R Z6168 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2326 109),(R Z7521 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3644⟩,⟨⟨(R Z323 u39 39),(R (R Z5226 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,(R Z6472 u24 24),Z1380,Z1380⟩,(R u49 Z2579 49),(R Z4029 u112 112)⟩,⟨⟨(R u76 Z539 76),Z5442,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6819 u24 24),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2999,(R (R Z4387 u38 38) u102 102)⟩,⟨⟨Z954,(R (R Z5666 u100 100) u107 107),Z954,Z954⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3351,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5097 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,(R (R Z6298 u16 16) u80 80),Z1198,Z1198⟩,⟨(R u45 Z2398 45),Z7609,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3737⟩,⟨⟨Z347,Z5267,Z347,Z347⟩,⟨Z1408,Z6540,Z1408,Z1408⟩,(R u56 Z2647 56),Z4194⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5489 u106 106) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 Z3083 124),(R Z4452 u112 112)⟩,⟨⟨Z997,(R (R (R Z5720 u38 38) u102 102) u112 112),Z997,Z997⟩,⟨Z1871,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1871,Z1871⟩,Z3460,Z4799⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5131 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1286 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2511 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3799⟩,⟨⟨Z395,(R (R Z5322 u84 84) u112 112),Z395,Z395⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z6628 u64 64),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u56 Z2789 56),(R Z4256 u84 84)⟩,⟨⟨(R Z745 u16 16),(R Z5537 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7107 u24 24),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z4519 u38 38) u102 102)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5810 u38 38) u102 102) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 Z2050 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3528,Z4827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z5960,Z1101,Z1101⟩,⟨Z2146,(R (R Z7453 u16 16) u80 80),Z2146,Z2146⟩,Z3542⟩,⟨⟨(R u1 Z207 1),(R Z5142 u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1307,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1307,Z1307⟩,⟨(R u113 Z2516 113),(R Z7682 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3830⟩,⟨⟨(R Z404 u80 80),(R Z5352 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1468 29),(R Z6700 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u103 Z2829 103),(R Z4263 u84 84)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5553 u38 38) u102 102) u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7188 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R (R Z3232 u61 61) u64 64),Z4550⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4884 u106 106) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z6020,Z1142,Z1142⟩,⟨(R u109 Z2313 109),(R Z7489 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3615⟩,⟨⟨Z294,(R Z5197 u84 84),Z294,Z294⟩,⟨Z1355,Z6420,Z1355,Z1355⟩,⟨(R u113 Z2551 113),Z7774,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3881⟩,⟨⟨(R u76 Z496 76),Z5418,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1494 93),Z6795,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2908 49),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z906,(R (R Z5612 u100 100) u112 112),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3318,(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5077 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1179,Z6204,Z1179,Z1179⟩,⟨(R u45 Z2333 45),(R Z7572 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3668⟩,⟨⟨(R u103 Z333 103),(R (R Z5238 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1385,Z6504,Z1385,Z1385⟩,(R u49 Z2590 49),(R Z4128 u84 84)⟩,⟨⟨Z555,Z5453,Z555,Z555⟩,⟨(R u93 Z1528 93),Z6833,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z3020 u60 60),(R Z4402 u112 112)⟩,⟨⟨Z962,(R (R Z5679 u38 38) u102 102),Z962,Z962⟩,⟨(R u103 Z1810 103),(R (R Z7405 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z3388,Z4773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5108 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z6308 u16 16) u80 80),Z1235,Z1235⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7629 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3761⟩,⟨⟨Z366,(R (R (R Z5279 u38 38) u102 102) u107 107),Z366,Z366⟩,⟨Z1414,(R Z6568 u64 64),Z1414,Z1414⟩,(R u113 Z2708 113),Z4212⟩,⟨⟨Z671,Z5510,Z671,Z671⟩,⟨(R u93 Z1580 93),Z7054,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z3089 124),(R Z4486 u106 106)⟩,⟨⟨Z1005,(R Z5742 u107 107),Z1005,Z1005⟩,⟨(R u103 Z2013 103),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3489,(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),Z5974,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2159 u44 44),(R (R Z7462 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3575⟩,⟨⟨Z247,(R (R (R Z5159 u38 38) u102 102) u107 107),Z247,Z247⟩,⟨Z1317,Z6358,Z1317,Z1317⟩,⟨(R u113 Z2521 113),Z7697,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3855⟩,⟨⟨(R u1 Z420 1),(R (R Z5366 u84 84) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1475 29),Z6746,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u103 Z2833 103),(R (R (R Z4278 u38 38) u84 84) u102 102)⟩,⟨⟨Z776,(R (R Z5567 u106 106) u112 112),Z776,Z776⟩,⟨Z1645,Z7219,Z1645,Z1645⟩,(R Z3237 u61 61),(R (R Z4568 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5057 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z6062,Z1146,Z1146⟩,⟨(R u109 Z2318 109),(R Z7500 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3619⟩,⟨⟨(R Z298 u102 102),Z5210,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1359,Z6434,Z1359,Z1359⟩,⟨(R u113 Z2555 113),(R Z7807 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3885⟩,⟨⟨Z512,(R Z5426 u112 112),Z512,Z512⟩,⟨Z1500,(R Z6806 u24 24),Z1500,Z1500⟩,(R u62 Z2953 62),(R Z4350 u112 112)⟩,⟨⟨(R Z930 u84 84),(R (R Z5633 u106 106) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7324,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3326,(R Z4705 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z6256,Z1184,Z1184⟩,⟨(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z7580,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126)⟩,Z3710⟩,⟨⟨Z340,Z5247,Z340,Z340⟩,⟨Z1395,Z6518,Z1395,Z1395⟩,(R u113 Z2604 113),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u76 Z599 76),Z5463,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1534 93),Z6848,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u124 Z3030 124),Z4423⟩,⟨⟨(R Z984 u84 84),(R (R Z5693 u107 107) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1822,Z1822⟩,Z3417,Z4783⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1251 u120 120),(R (R Z6316 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7641 u24 24),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3765⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5293 u106 106) u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1435 u60 60),Z6588,(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u62 (R u56 Z2745 56) 62),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R Z695 u16 16),Z5520,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 (R u108 Z3095 108) 124),(R Z4494 u112 112)⟩,⟨⟨Z1042,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1042,Z1042⟩,⟨(R u103 Z2026 103),(R (R Z7435 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3503,Z4814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,Z5986,Z1124,Z1124⟩,⟨(R Z2210 u44 44),(R (R Z7477 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3585⟩,⟨⟨(R Z270 u38 38),(R (R Z5173 u106 106) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1327,Z6388,Z1327,Z1327⟩,⟨(R u49 Z2527 49),(R Z7726 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3873⟩,⟨⟨Z465,(R (R (R Z5377 u84 84) u100 100) u112 112),Z465,Z465⟩,⟨(R u93 Z1485 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u56 Z2846 56),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5580 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1654,(R (R Z7294 u16 16) u80 80),Z1654,Z1654⟩,Z3258,(R (R (R Z4597 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5061,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R (R Z6112 u16 16) u80 80),Z1161,Z1161⟩,⟨(R u109 Z2322 109),(R (R Z7511 u24 24) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3637⟩,⟨⟨Z308,(R Z5215 u106 106),Z308,Z308⟩,⟨Z1370,(R Z6452 u24 24),Z1370,Z1370⟩,(R u49 Z2576 49),(R (R Z4015 u38 38) u102 102)⟩,⟨⟨Z531,(R Z5436 u106 106),Z531,Z531⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6813,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u124 Z2976 124),Z4378⟩,⟨⟨Z936,(R Z5656 u106 106),Z936,Z936⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z7342 u24 24) u64 64),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3335,Z4754⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5092 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,(R Z6292 u64 64),Z1195,Z1195⟩,⟨(R u45 Z2386 45),Z7589,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3722⟩,⟨⟨(R u103 Z344 103),(R (R Z5259 u38 38) u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1403,Z6533,Z1403,Z1403⟩,(R u113 Z2615 113),Z4188⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z5476 u38 38) u102 102) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1556 29),(R Z6873 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u124 Z3079 124),(R Z4449 u112 112)⟩,⟨⟨Z991,(R (R Z5712 u100 100) u112 112),Z991,Z991⟩,⟨Z1834,(R (R Z7419 u16 16) u80 80),Z1834,Z1834⟩,Z3455,(R Z4788 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5126,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2507 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3774⟩,⟨⟨Z389,(R Z5306 u112 112),Z389,Z389⟩,⟨(R u124 Z1443 124),Z6608,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4250⟩,⟨⟨(R Z721 u80 80),(R Z5527 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),Z7084,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4516 u100 100)⟩,⟨⟨Z1065,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1065,Z1065⟩,⟨Z2030,(R (R Z7440 u16 16) u80 80),Z2030,Z2030⟩,Z3524,(R Z4821 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z6006,Z1134,Z1134⟩,⟨(R u45 Z2301 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3595⟩,⟨⟨Z284,(R Z5186 u112 112),Z284,Z284⟩,⟨Z1341,Z6406,Z1341,Z1341⟩,⟨(R u49 Z2531 49),Z7742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3877⟩,⟨⟨Z478,(R (R Z5402 u84 84) u106 106),Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5599 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1658 u80 80),(R (R Z7305 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z3263,(R (R (R Z4603 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5067 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1171 u24 24),(R (R Z6174 u16 16) u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2328 109),Z7552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3647⟩,⟨⟨(R Z326 u39 39),(R Z5228 u106 106),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1381,(R Z6476 u24 24),Z1381,Z1381⟩,(R u49 Z2586 49),(R Z4030 u112 112)⟩,⟨⟨(R u76 Z541 76),Z5443,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1508 29),(R Z6820 u24 24),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z3011,(R (R Z4388 u38 38) u102 102)⟩,⟨⟨Z955,(R (R Z5667 u100 100) u112 112),Z955,Z955⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z7400 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z3352,(R Z4763 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5101,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,(R (R Z6300 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7610,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3756⟩,⟨⟨Z353,(R (R (R Z5268 u38 38) u100 100) u102 102),Z353,Z353⟩,⟨Z1409,Z6548,Z1409,Z1409⟩,(R Z2652 u60 60),Z4198⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5493 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 (R u108 Z3084 108) 124),Z4466⟩,⟨⟨Z998,(R (R Z5724 u38 38) u102 102),Z998,Z998⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z3462,Z4800⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5132 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1287 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2512 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3823⟩,⟨⟨Z398,(R (R Z5335 u84 84) u112 112),Z398,Z398⟩,⟨(R u76 Z1451 76),Z6656,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u56 Z2794 56),(R Z4258 u84 84)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5542 u38 38) u100 100) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7112 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4520 u38 38) u102 102)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R Z7445 u16 16) u80 80),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,Z3531,(R Z4828 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4838,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5968,Z1114,Z1114⟩,⟨Z2156,(R (R Z7455 u16 16) u80 80),Z2156,Z2156⟩,Z3559⟩,⟨⟨(R u65 Z221 65),(R Z5143 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1309,Z1309⟩,⟨(R u113 Z2517 113),(R Z7683 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3848⟩,⟨⟨(R Z405 u80 80),(R (R Z5353 u84 84) u100 100),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1470 29),Z6732,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u103 Z2830 103),(R Z4266 u84 84)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5554 u38 38) u102 102) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1637,(R (R Z7194 u16 16) u80 80),Z1637,Z1637⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4553 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4888 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,Z6024,Z1143,Z1143⟩,⟨(R u109 Z2314 109),Z7490,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3616⟩,⟨⟨(R Z295 u102 102),(R (R Z5202 u84 84) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1356,Z6426,Z1356,Z1356⟩,⟨(R u113 Z2552 113),(R Z7775 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3882⟩,⟨⟨(R u76 Z497 76),Z5419,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1495 93),Z6800,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2913 49),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z907,(R (R (R Z5619 u38 38) u102 102) u107 107),Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3321,(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5079 u38 38) u84 84) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,(R (R Z6236 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7573 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3670⟩,⟨⟨Z334,(R Z5241 u107 107),Z334,Z334⟩,⟨Z1386,Z6510,Z1386,Z1386⟩,(R u49 Z2591 49),Z4130⟩,⟨⟨(R Z564 u107 107),(R (R Z5455 u38 38) u102 102),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1529 93),Z6834,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z3021 u60 60),(R Z4404 u112 112)⟩,⟨⟨Z979,(R (R Z5687 u106 106) u107 107),Z979,Z979⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7406 u16 16) u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3393,(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5109 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1241,(R (R Z6309 u16 16) u80 80),Z1241,Z1241⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7635 u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3762⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z5280 u38 38) u102 102) u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1415,Z6572,Z1415,Z1415⟩,(R u113 Z2720 113),(R Z4216 u100 100)⟩,⟨⟨(R Z692 u16 16),(R (R Z5512 u38 38) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 (R u108 Z3090 108) 124),(R Z4487 u106 106)⟩,⟨⟨Z1009,(R Z5746 u112 112),Z1009,Z1009⟩,⟨(R u103 Z2022 103),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3495,(R Z4808 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4850 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),Z5978,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2205,(R (R Z7463 u16 16) u80 80),Z2205,Z2205⟩,Z3577⟩,⟨⟨Z249,(R (R (R Z5160 u38 38) u102 102) u112 112),Z249,Z249⟩,⟨Z1321,Z6378,Z1321,Z1321⟩,⟨(R u49 Z2524 49),Z7706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩,⟨⟨(R u65 Z446 65),(R (R Z5368 u84 84) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),(R Z6747 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2835 u120 120),(R (R (R Z4280 u38 38) u84 84) u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5571 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1647,(R Z7233 u24 24),Z1647,Z1647⟩,Z3244,(R (R Z4569 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5058,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z6080,Z1147,Z1147⟩,⟨(R u109 Z2319 109),(R Z7501 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3620⟩,⟨⟨(R Z299 u102 102),Z5211,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1360,Z6436,Z1360,Z1360⟩,⟨(R u113 Z2556 113),(R Z7817 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3886⟩,⟨⟨Z525,Z5430,Z525,Z525⟩,⟨(R u29 Z1501 29),Z6807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u62 Z2964 62),Z4366⟩,⟨⟨(R Z931 u84 84),(R (R Z5638 u107 107) u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1735 u38 38),(R Z7332 u24 24),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3327,(R Z4706 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5089,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,Z6260,Z1186,Z1186⟩,⟨Z2382,Z7582,Z2382,Z2382⟩,Z3716⟩,⟨⟨(R u103 Z341 103),(R (R Z5249 u38 38) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1396,Z6520,Z1396,Z1396⟩,(R u113 Z2605 113),(R (R Z4155 u38 38) u102 102)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5468 u100 100) u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1553,(R Z6855 u64 64),Z1553,Z1553⟩,(R u124 Z3032 124),Z4426⟩,⟨⟨(R Z985 u84 84),(R Z5697 u107 107),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1824,Z1824⟩,Z3427,(R Z4785 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5118 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6320 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u49 Z2492 49),(R (R Z7642 u24 24) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3767⟩,⟨⟨Z380,(R Z5297 u106 106),Z380,Z380⟩,⟨(R (R Z1437 u12 12) u60 60),Z6592,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u62 (R u56 Z2749 56) 62),(R Z4227 u106 106)⟩,⟨⟨(R Z718 u80 80),(R (R Z5523 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z3096 124),(R Z4495 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5774 u100 100) u107 107) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2027 103),(R (R Z7436 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3506,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,Z5988,Z1127,Z1127⟩,⟨(R Z2211 u44 44),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3589⟩,⟨⟨Z275,(R Z5177 u106 106),Z275,Z275⟩,⟨Z1329,Z6392,Z1329,Z1329⟩,⟨(R u49 Z2528 49),(R Z7729 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩,⟨⟨Z466,(R (R Z5381 u84 84) u100 100),Z466,Z466⟩,⟨(R u93 Z1486 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u56 Z2852 56),(R Z4310 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5587,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z7299 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3259,(R (R (R Z4598 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z6132,Z1167,Z1167⟩,⟨(R u109 Z2323 109),Z7516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3639⟩,⟨⟨Z314,(R Z5216 u107 107),Z314,Z314⟩,⟨Z1374,(R Z6456 u24 24),Z1374,Z1374⟩,(R u49 Z2577 49),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z532,(R Z5437 u107 107),Z532,Z532⟩,⟨(R u29 Z1505 29),(R Z6817 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u124 Z2987 124),(R Z4384 u100 100)⟩,⟨⟨Z941,(R Z5658 u112 112),Z941,Z941⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z7352 u64 64),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3337,Z4755⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5093 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R (R Z6294 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u45 Z2394 45),Z7597,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3733⟩,⟨⟨(R u103 Z345 103),(R Z5262 u107 107),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1406,Z6536,Z1406,Z1406⟩,(R u113 Z2616 113),(R Z4190 u84 84)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5480 u38 38) u102 102),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 Z3080 124),(R Z4450 u112 112)⟩,⟨⟨Z992,(R (R (R Z5718 u38 38) u102 102) u106 106),Z992,Z992⟩,⟨Z1837,(R (R Z7421 u16 16) u80 80),Z1837,Z1837⟩,Z3456,(R (R Z4792 u84 84) u106 106)⟩⟩,⟨⟨⟨Z164,Z5127,Z164,Z164⟩,⟨Z1278,(R (R Z6332 u16 16) u80 80),Z1278,Z1278⟩,⟨(R u113 Z2509 113),(R Z7654 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3793⟩,⟨⟨Z391,(R Z5316 u84 84),Z391,Z391⟩,⟨(R u76 Z1445 76),Z6620,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4252⟩,⟨⟨Z722,(R (R Z5533 u38 38) u102 102),Z722,Z722⟩,⟨(R u93 Z1595 93),Z7089,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4517 u38 38) u102 102)⟩,⟨⟨(R u93 Z1070 93),(R (R (R (R Z5802 u38 38) u102 102) u107 107) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 Z2047 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3525,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4870 u38 38) u102 102) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,Z6008,Z1135,Z1135⟩,⟨(R u45 Z2302 45),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3596⟩,⟨⟨Z285,(R Z5193 u84 84),Z285,Z285⟩,⟨Z1344,Z6408,Z1344,Z1344⟩,⟨(R u49 Z2532 49),(R Z7747 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3878⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5403 u84 84) u107 107) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4318⟩,⟨⟨Z883,(R Z5603 u112 112),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 Z3297 124),(R (R (R Z4604 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5068 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),(R (R Z6176 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2329,(R Z7560 u64 64),Z2329,Z2329⟩,Z3651⟩,⟨⟨Z328,(R Z5229 u107 107),Z328,Z328⟩,⟨Z1382,(R (R Z6492 u24 24) u64 64),Z1382,Z1382⟩,(R u49 Z2587 49),(R Z4032 u112 112)⟩,⟨⟨(R u76 Z543 76),(R (R Z5445 u38 38) u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6823 u24 24),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z3016,(R Z4394 u106 106)⟩,⟨⟨Z958,(R (R (R Z5673 u38 38) u102 102) u106 106),Z958,Z958⟩,⟨Z1765,(R (R Z7401 u16 16) u80 80),Z1765,Z1765⟩,Z3357,Z4769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5102,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1200,Z1200⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7611 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3758⟩,⟨⟨Z354,(R (R Z5270 u100 100) u106 106),Z354,Z354⟩,⟨Z1410,Z6552,Z1410,Z1410⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),Z4203⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5494 u107 107) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 (R u108 Z3086 108) 124),Z4470⟩,⟨⟨Z999,(R (R Z5732 u106 106) u107 107),Z999,Z999⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3463,Z4801⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5133 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1292 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2513 113),(R Z7678 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3826⟩,⟨⟨(R Z400 u80 80),(R Z5341 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u124 Z1452 124),Z6660,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u56 Z2796 56),(R Z4260 u84 84)⟩,⟨⟨(R Z748 u16 16),(R (R Z5546 u100 100) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7127 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4530 u107 107)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5842 u106 106) u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3536,(R (R Z4829 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4842 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R (R Z5970 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2157 u44 44),(R (R Z7459 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3566⟩,⟨⟨(R u65 Z232 65),(R (R Z5152 u100 100) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1311,Z1311⟩,⟨(R u113 Z2518 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3852⟩,⟨⟨Z406,(R (R Z5358 u84 84) u112 112),Z406,Z406⟩,⟨(R u29 Z1473 29),(R Z6736 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2831,(R Z4268 u84 84)⟩,⟨⟨(R Z773 u80 80),(R (R Z5558 u38 38) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,(R (R Z7196 u16 16) u80 80),Z1639,Z1639⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4889 u107 107) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,(R Z6028 u64 64),Z1144,Z1144⟩,⟨(R u109 Z2315 109),Z7495,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨(R Z296 u102 102),(R (R Z5203 u84 84) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1357,Z6428,Z1357,Z1357⟩,⟨(R u113 Z2553 113),(R Z7786 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3883⟩,⟨⟨(R u76 Z499 76),(R (R Z5422 u38 38) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1497 93),Z6801,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2934 113),(R Z4347 u107 107)⟩,⟨⟨Z926,(R (R (R Z5620 u38 38) u102 102) u112 112),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7318,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3323,(R Z4671 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5081 u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z6244,Z1181,Z1181⟩,⟨(R u45 Z2336 45),(R Z7576 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3707⟩,⟨⟨(R u103 Z335 103),(R Z5242 u112 112),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1388,Z6512,Z1388,Z1388⟩,(R u113 Z2602 113),Z4132⟩,⟨⟨(R u76 Z593 76),(R Z5457 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z6840,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u124 Z3026 124),Z4418⟩,⟨⟨Z980,(R (R Z5688 u106 106) u112 112),Z980,Z980⟩,⟨Z1819,(R (R Z7408 u16 16) u80 80),Z1819,Z1819⟩,Z3395,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5110 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z6310 u16 16) u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7637 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3763⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5284 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1418,Z6580,Z1418,Z1418⟩,Z2734,(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R Z693 u16 16),(R Z5515 u107 107),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 (R u108 Z3092 108) 124),(R Z4490 u107 107)⟩,⟨⟨(R Z1010 u24 24),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2024 103),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3498,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4852 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1121 u24 24),Z5980,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2208,(R (R Z7466 u16 16) u80 80),Z2208,Z2208⟩,Z3581⟩,⟨⟨Z258,(R (R Z5164 u38 38) u102 102),Z258,Z258⟩,⟨Z1322,Z6384,Z1322,Z1322⟩,⟨(R u49 Z2525 49),(R Z7711 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩,⟨⟨Z455,(R Z5372 u84 84),Z455,Z455⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6779 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u56 Z2841 56),(R (R Z4292 u84 84) u107 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5572 u107 107) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1650,(R Z7286 u64 64),Z1650,Z1650⟩,Z3246,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5059,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R Z6100 u64 64),Z1148,Z1148⟩,⟨(R u109 Z2320 109),(R Z7506 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3632⟩,⟨⟨Z300,(R Z5212 u100 100),Z300,Z300⟩,⟨Z1368,Z6444,Z1368,Z1368⟩,⟨(R u113 Z2557 113),(R Z7847 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3989⟩,⟨⟨Z529,Z5432,Z529,Z529⟩,⟨(R u29 Z1502 29),Z6810,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u62 Z2965 62),Z4370⟩,⟨⟨(R Z932 u84 84),(R Z5646 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R Z7339 u24 24),Z1736,Z1736⟩,Z3331,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5090,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,Z6264,Z1190,Z1190⟩,⟨(R u45 Z2383 45),Z7583,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3718⟩,⟨⟨(R u103 Z342 103),(R Z5253 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1400,Z6528,Z1400,Z1400⟩,(R u113 Z2613 113),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1554 29),Z6857,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u124 Z3034 124),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R Z986 u84 84),(R Z5701 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R (R Z7412 u16 16) u80 80),Z1828,Z1828⟩,Z3451,(R Z4786 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5121 u107 107),Z141,Z141⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z6326 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u49 Z2505 49),(R Z7643 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3769⟩,⟨⟨Z382,(R (R Z5298 u107 107) u112 112),Z382,Z382⟩,⟨Z1440,Z6596,Z1440,Z1440⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4231 u107 107)⟩,⟨⟨(R Z719 u80 80),(R Z5525 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 (R u108 Z3097 108) 124),(R Z4496 u112 112)⟩,⟨⟨(R u29 Z1051 29),(R (R Z5782 u100 100) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2028 103),(R (R Z7438 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3512,(R (R Z4817 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4863 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,Z5996,Z1132,Z1132⟩,⟨(R Z2212 u44 44),(R (R Z7481 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3591⟩,⟨⟨Z276,(R (R Z5178 u107 107) u112 112),Z276,Z276⟩,⟨Z1330,(R Z6400 u64 64),Z1330,Z1330⟩,⟨(R u49 Z2529 49),Z7733,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3875⟩,⟨⟨Z476,(R (R (R (R Z5385 u38 38) u84 84) u102 102) u112 112),Z476,Z476⟩,⟨(R u93 Z1487 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4312 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z7301 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z3260,(R (R (R Z4599 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5063 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1169 u24 24),Z6136,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2325 109),Z7517,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3642⟩,⟨⟨Z317,(R Z5217 u112 112),Z317,Z317⟩,⟨Z1375,(R Z6460 u24 24),Z1375,Z1375⟩,(R u49 Z2578 49),(R Z4027 u107 107)⟩,⟨⟨(R Z536 u12 12),(R Z5438 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),(R Z6818 u24 24),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2997 u106 106) u126 126),(R (R Z4386 u38 38) u102 102)⟩,⟨⟨Z953,Z5662,Z953,Z953⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7398 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3339,(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5095 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,(R (R Z6296 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u45 Z2395 45),Z7606,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3735⟩,⟨⟨(R u103 Z346 103),(R Z5263 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1407,Z6537,Z1407,Z1407⟩,(R u113 Z2617 113),(R Z4192 u84 84)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5488 u106 106) u107 107),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u124 (R u108 Z3081 108) 124),(R Z4451 u112 112)⟩,⟨⟨Z993,(R (R (R Z5719 u38 38) u102 102) u107 107),Z993,Z993⟩,⟨(R Z1844 u44 44),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3458,(R (R Z4794 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5129 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2510 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3794⟩,⟨⟨Z392,(R (R Z5320 u84 84) u106 106),Z392,Z392⟩,⟨(R u124 Z1446 124),(R Z6626 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2787,(R Z4254 u84 84)⟩,⟨⟨Z724,(R Z5535 u106 106),Z724,Z724⟩,⟨Z1606,(R Z7106 u64 64),Z1606,Z1606⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u56 Z2049 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3527,Z4826⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4871 u38 38) u102 102) u112 112),Z35,Z35⟩,⟨Z1136,Z6012,Z1136,Z1136⟩,⟨(R u45 Z2305 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3613⟩,⟨⟨Z287,(R Z5195 u84 84),Z287,Z287⟩,⟨Z1348,Z6412,Z1348,Z1348⟩,⟨(R u113 Z2549 113),(R Z7758 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3879⟩,⟨⟨(R u76 Z486 76),(R (R Z5407 u84 84) u107 107),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2895 49),Z4322⟩,⟨⟨Z894,Z5607,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7307,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R Z4618 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),Z6196,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2330 45),(R Z7567 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3656⟩,⟨⟨(R u103 Z330 103),(R Z5230 u112 112),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1383,Z6496,Z1383,Z1383⟩,(R u49 Z2588 49),Z4124⟩,⟨⟨(R u76 Z544 76),(R Z5447 u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6824 u24 24),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z3018,(R Z4398 u107 107)⟩,⟨⟨Z959,(R (R (R Z5674 u38 38) u102 102) u107 107),Z959,Z959⟩,⟨(R Z1788 u39 39),(R (R Z7402 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3372,Z4771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5103,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,(R (R (R Z6304 u16 16) u24 24) u80 80),Z1229,Z1229⟩,⟨(R u109 Z2424 109),Z7618,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3759⟩,⟨⟨Z357,(R (R Z5272 u100 100) u112 112),Z357,Z357⟩,⟨Z1411,Z6556,Z1411,Z1411⟩,(R u49 Z2682 49),Z4206⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5502 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z6977 u24 24),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z3087 124),(R Z4476 u100 100)⟩,⟨⟨Z1003,(R (R Z5733 u106 106) u112 112),Z1003,Z1003⟩,⟨(R u103 Z2009 103),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3465,Z4802⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5139 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2514 113),(R Z7679 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3827⟩,⟨⟨(R Z401 u80 80),(R (R Z5347 u84 84) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z6672 u64 64),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u103 Z2827 103),(R Z4261 u84 84)⟩,⟨⟨Z750,(R Z5550 u100 100),Z750,Z750⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7162 u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u62 (R Z3183 u61 61) 62),(R Z4531 u107 107)⟩,⟨⟨Z1091,(R (R Z5846 u106 106) u112 112),Z1091,Z1091⟩,⟨(R u109 Z2128 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3538,(R Z4831 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20476 ok20476)
