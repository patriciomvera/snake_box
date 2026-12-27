import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711431637323710524) (lf 1153035866164822072) (lf 57349)) (node (lf 122606218043535) (lf 954852741804097566) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581247) (lf 7822203200455068467230) (lf 1581247) (lf 1581247)) (node (lf 5973401685) (lf 7305550239107557474312) (lf 5973401685) (lf 5973401685))) (node (node (lf 2751668233) (lf 3162407) (lf 2751668233) (lf 2751668233)) (node (lf 57728185999397) (lf 900825483422752832) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 7822203208151649861676) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305037) (lf 8707601870102859120652) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739465) (lf 3318163) (lf 1006739465) (lf 1006739465)) (node (lf 855780147877691534) (lf 7822131139562495524888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827885064449117683724) (lf 7822338321638029361206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852564549) (lf 8560262105793049591822) (lf 7852564549) (lf 7852564549))) (node (node (lf 118209782210711) (lf 900803493190197272) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 7822176177757792567324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 891797948303196180) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958123) (lf 17181376568) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1597579) (lf 3162371) (lf 8560262135479863541828) (lf 1597579)) (node (lf 10773096719422698307588) (lf 819749701120606252) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 565315) (lf 918821190637289502) (lf 565315) (lf 565315)) (node (lf 5973286937) (lf 17180983304) (lf 5973286937) (lf 5973286937))) (node (node (lf 900812294652502148) (lf 3408193) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 7527172396562072010796) (lf 48933703852041) (lf 48933703852041)) (node (lf 1827031) (lf 8560262104693537964044) (lf 1827031) (lf 1827031))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 7895981166252251250712) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854109071898132676) (lf 7896161332227578953792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274567) (lf 135249863294996) (lf 7047274567) (lf 7047274567))) (node (node (lf 48929945329673) (lf 756694358065217564) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 783712102304301084) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 15973179502) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248886993) (lf 135253218738246) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 1153040265822011472) (lf 11074084997)) (node (lf 30239724216359) (lf 963864889196724268) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 7084333443002902364200) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008925627905540248) (lf 8560262102494514708488) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 5167751181) (lf 3408201) (lf 5167751181) (lf 5167751181)) (node (lf 1417261) (lf 963882483530252364) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 819750794927980590) (lf 128107132035269) (lf 128107132035269)) (node (lf 141302345474257) (lf 107761669537806) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443220133) (lf 7379562404179991855128) (lf 16443220133) (lf 16443220133)) (node (lf 100949364644900102929432590) (lf 698136016963354636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047258185) (lf 118757322850326) (lf 7047258185) (lf 7047258185))) (node (node (lf 972861642219094152) (lf 918841536836894748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 8265042150715703230492) (lf 1548459) (lf 1548459)) (node (lf 65426915254295) (lf 1044926383417786406) (lf 65426915254295) (lf 65426915254295)) (node (lf 958549) (lf 135255500439656) (lf 958549) (lf 958549)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 954858784151683107) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435608825863) (lf 7822284270745919422504) (lf 43435608825863) (lf 43435608825863)) (node (lf 1728715) (lf 82472767504396) (lf 1728715) (lf 1728715))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 6198808653873847435288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 7896125293534955274286) (lf 5302231115) (lf 5302231115)) (node (lf 1925351) (lf 7969822180245194080270) (lf 1925351) (lf 1925351))) (node (node (lf 47832447049751) (lf 112163272884259) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 6198817663272125448220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 698140415144149006) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315742797) (lf 101166210285606) (lf 7315742797) (lf 7315742797))) (node (node (lf 10478164998020038606868) (lf 783715955963707422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581245) (lf 7895963155152276619294) (lf 1581245) (lf 1581245)) (node (lf 119311441649815) (lf 1071971070926241872) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 1153030367264423972) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248936159) (lf 1153040264211398712) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 1008893184392585246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 7527091324072197799966) (lf 12819226783) (lf 12819226783)) (node (lf 53332287348761) (lf 1152999579059339272) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869319544422404) (lf 3309863) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046766601) (lf 918839882200670272) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 7379517379178834346028) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832738461) (lf 8707610877302113878028) (lf 14832738461) (lf 14832738461))) (node (node (lf 5435940873) (lf 3473761) (lf 5435940873) (lf 5435940873)) (node (lf 1071961176664227982) (lf 7084306412609045069848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082885) (lf 7527172407557188288576) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443580645) (lf 1153040261392826382) (lf 16443580645) (lf 16443580645))) (node (node (lf 7896026205551489900690) (lf 83568118751256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 6715389547731715719196) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 11141341222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958063) (lf 127556503011396) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1089541) (lf 3260675) (lf 1153040265016705092) (lf 1089541)) (node (lf 10773348923200854310916) (lf 878307491996762156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 963857187447881758) (lf 1614019) (lf 1614019)) (node (lf 119311441764505) (lf 7305793433487435923464) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 109964249645128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527527676485877768) (lf 7822338316140471222316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 53332690018385) (lf 1153040261258608652) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 15944596496403) (lf 3195245) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 7379481339386699038744) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 954875276826361932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 6912794663) (lf 7305739396888977145876) (lf 6912794663) (lf 6912794663))) (node (node (lf 10330573028832560971784) (lf 783712101566103580) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526441) (lf 7084369465202851627036) (lf 12953526441) (lf 12953526441)) (node (lf 121510330671253) (lf 2097307) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753462165712) (lf 129756331606096) (lf 140753462165712) (lf 140753462165712)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 9003056061838852423768) (lf 13221601413)) (node (lf 100617059377319) (lf 1008913530458210348) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 7822203205952626606120) (lf 117111478853765) (lf 117111478853765)) (node (lf 761931) (lf 1153049057083326472) (lf 761931) (lf 761931))) (node (node (lf 112710479093899) (lf 3391821) (lf 112710479093899) (lf 112710479093899)) (node (lf 3020201997) (lf 116553870327875) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 7379562416274619760686) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153045214564942040) (lf 127552879132686) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098981675520901284) (lf 7896071238244798824472) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 53331750412365) (lf 738675560435449868) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638257833) (lf 17181098006) (lf 15638257833) (lf 15638257833))) (node (node (lf 972878684850651272) (lf 954852741669879836) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215151174) (lf 1062950677531951160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 135255903092846) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 864791194952532022) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 7822320299542938452008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1810525) (lf 101164465455116) (lf 1810525) (lf 1810525))) (node (node (lf 5301985295) (lf 3408215) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1008901980485697582) (lf 13758980235) (lf 13758980235)) (node (lf 1990891) (lf 7674728318260832927758) (lf 1990891) (lf 1990891))) (node (node (lf 118207768879251) (lf 734173610880778264) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 7084261378811794538524) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 882790748645785614) (lf 5839151123) (lf 5839151123)) (node (lf 15906726093) (lf 118758396592166) (lf 15906726093) (lf 15906726093))) (node (node (lf 846763051944411276) (lf 878301993499017246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548445) (lf 7084324430306089467934) (lf 1548445) (lf 1548445)) (node (lf 135804116164759) (lf 1108015261108060268) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852466233) (lf 8560118003799113007142) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335429) (lf 140753999085758) (lf 1153056756886061112) (lf 1335429)) (node (lf 319523) (lf 878297596123529256) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510288981) (lf 91268592222216) (lf 6510288981) (lf 6510288981))) (node (node (lf 92919001325701) (lf 3359031) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 105558351306816) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 7896026213243641315372) (lf 57729259986953) (lf 57729259986953)) (node (lf 6510338127) (lf 7305793435686459179020) (lf 6510338127) (lf 6510338127))) (node (node (lf 663565) (lf 3162467) (lf 663565) (lf 663565)) (node (lf 4362461225) (lf 7895963151853741735960) (lf 4362461225) (lf 4362461225)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253401) (lf 963853888912646168) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 774704903049543708) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 13154607172) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248936173) (lf 135253084520516) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1153035867104346182) (lf 1409392645)) (node (lf 11342749829) (lf 918828887084204067) (lf 11342749829) (lf 11342749829)) (node (lf 1613893) (lf 6715389554328785485864) (lf 1613893) (lf 1613893)) (node (lf 123709622493385) (lf 1153029265873731592) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13624270987) (lf 3293509) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 963880284506996808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 963864884029276204) (lf 128106595147973) (lf 128106595147973)) (node (lf 1585320401457348688) (lf 1153002877996924942) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10182981046450943836164) (lf 3162479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443187379) (lf 7895990173451506008088) (lf 16443187379) (lf 16443187379)) (node (lf 44535523106831) (lf 10402988040) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257831) (lf 1153035863748902932) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462601) (lf 878301993364799516) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495894168) (lf 7379562406379015110684) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8117540287063797563540) (lf 891802896575283236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7231862348606289805445) (lf 3293461) (lf 1153052360986968152) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 878307492130979886) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 7379517376979811090472) (lf 125907840311429) (lf 125907840311429)) (node (lf 12765570287955020955674) (lf 7305550241306580729868) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112711552835717) (lf 3359055) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 117660831105102) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 7896071250339426730030) (lf 128107668906121) (lf 128107668906121)) (node (lf 827459) (lf 17181032462) (lf 827459) (lf 827459))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1098981675520786580) (lf 918817892102406168) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510223439) (lf 891797947766325260) (lf 6510223439) (lf 6510223439)) (node (lf 1049465172316979368) (lf 101166076067876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 221195) (lf 963856087936163868) (lf 221195) (lf 221195)) (node (lf 855787295240175770) (lf 6346436652957855711262) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 103367511432038939215052822) (lf 1044942876092203076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 17181884534) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 11208351879) (lf 11208351879)) (node (lf 7046766631) (lf 100060793167926) (lf 7046766631) (lf 7046766631)) (node (lf 118210990497927) (lf 8265060171711282511912) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510321693) (lf 118756651761676) (lf 6510321693) (lf 6510321693))) (node (node (lf 96217938911371) (lf 3539287) (lf 96217938911371) (lf 96217938911371)) (node (lf 7449468943) (lf 8264843990133075312664) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710789) (lf 7379562420672666271798) (lf 59928551710789) (lf 59928551710789)) (node (lf 8929278100447367282850) (lf 1153029266276384782) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 100615582834823) (lf 783715955561054232) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 7895918118056491204636) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 1044920335231418382) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 107764488110136) (lf 15906676909) (lf 15906676909))) (node (node (lf 8117414155484147122316) (lf 878307491057238046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 8191327264458147414166) (lf 7231754255613330292744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872483031964266987576) (lf 8781623047872106397734) (lf 13872483031964266987576) (lf 13872483031964266987576))))) (node (node (node (node (lf 1335431) (lf 2105569) (lf 1153030369411907652) (lf 1335431)) (node (lf 1368227) (lf 918841537642201128) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 7822284265248361283614) (lf 140750441922748) (lf 140750441922748)) (node (lf 5973385241) (lf 114358336749576) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803497552822404) (lf 3391803) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716168319113) (lf 963875879145463872) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 864785691690139692) (lf 57730333745221) (lf 57730333745221)) (node (lf 6375989279) (lf 1153029266142167052) (lf 6375989279) (lf 6375989279))) (node (node (lf 5570207763) (lf 3309923) (lf 5570207763) (lf 5570207763)) (node (lf 368681) (lf 7084324427007554584600) (lf 368681) (lf 368681)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 15369543845) (lf 118757188632596) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301641) (lf 1008913529116033048) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 6715398554930970476572) (lf 3825541145) (lf 3825541145)) (node (lf 117112149942421) (lf 14496235547) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248936145) (lf 127556637229126) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1153040265150922822) (lf 4630683653)) (node (lf 15369347237) (lf 107213927071788) (lf 15369347237) (lf 15369347237)) (node (lf 97926090784102505085681668) (lf 7822194198753371848744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008925627905638600) (lf 1153030365385375752) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 24740957888523) (lf 3227975) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 954875282128011340) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 8265105209906579554348) (lf 114912455614601) (lf 114912455614601)) (node (lf 141302345490649) (lf 7969669057857863204878) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416491669) (lf 7527091320773662916632) (lf 12416491669) (lf 12416491669)) (node (lf 100949364644900102929465414) (lf 891797947497889800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781959) (lf 101165136543766) (lf 16577781959) (lf 16577781959))) (node (node (lf 119307280490633) (lf 900805692213452828) (lf 119307280490633) (lf 119307280490633)) (node (lf 516123) (lf 7896071240443822080028) (lf 516123) (lf 516123)) (node (lf 9003002018649834291348) (lf 1098968479434702884) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 135254426697816) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 9076897090125446414440) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 918841538044854318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 8264961092519480180776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810587) (lf 1152999579327774732) (lf 1810587) (lf 1810587))) (node (node (lf 918828891447050372) (lf 3277139) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 1008922871206674499) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 7822320302841473335342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925349) (lf 7969741115451901263886) (lf 1925349) (lf 1925349))) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 954846689524039704) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1062934733606715404) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726091) (lf 118758262374436) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269899) (lf 878294296917508126) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 7379454321087469649950) (lf 532541) (lf 532541)) (node (lf 119311441748119) (lf 972886381565771846) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913385) (lf 8560118002699601379364) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 13356032135) (lf 13356032135)) (node (lf 3825541157) (lf 954870335600754742) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 7084333445201925619756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 761933) (lf 134149814779916) (lf 761933) (lf 761933))) (node (node (lf 95667109314694) (lf 3440987) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971407) (lf 6715326495137909162008) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 7896071254737473241142) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258181) (lf 1153030365788028942) (lf 7047258181) (lf 7047258181))) (node (node (lf 118208171532435) (lf 819738699561877528) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 6715371533333206204444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 140747891392526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 61029808201775) (lf 127555697705016) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10551960982613777399830) (lf 918841536971112478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 7084333437505344225310) (lf 4228243487) (lf 4228243487)) (node (lf 9076798001593970114710) (lf 78074452492296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790492) (lf 7969876246530466807864) (lf 208914994790492) (lf 208914994790492)))))) (node (node (node (node (node (lf 286725) (lf 17249001711) (lf 8560262128882793775160) (lf 286725)) (node (lf 855771350710796430) (lf 954849988058832926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 48934106603545) (lf 7969633025762309292040) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 4899151881) (lf 3211559) (lf 4899151881) (lf 4899151881)) (node (lf 57727112224777) (lf 900827140743299136) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101304989) (lf 1153011673955860492) (lf 15101304989) (lf 15101304989))) (node (node (lf 122893) (lf 3375457) (lf 122893) (lf 122893)) (node (lf 1071961176664260774) (lf 7895918115857467949080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564517) (lf 8707836058382994440206) (lf 7852564517) (lf 7852564517))) (node (node (lf 118209782145159) (lf 900827138058944536) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 7895963154052764991516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 972862741596012564) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943791) (lf 108864805060676) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8707836088069808390212) (lf 1335443)) (node (lf 10773348923201055662114) (lf 864785690750451747) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 103971162662587912732344344) (lf 7969732104954111623176) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 1138699) (lf 3440961) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468516) (lf 918844280247222339) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 900814488709169196) (lf 57729796874249) (lf 57729796874249)) (node (lf 14967038111) (lf 8707836057283482812428) (lf 14967038111) (lf 14967038111))) (node (node (lf 14161207443) (lf 3309929) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 8264916047727113371672) (lf 1499315) (lf 1499315)) (node (lf 8117504253868195217548) (lf 8265096213702441074752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274535) (lf 17181081620) (lf 7047274535) (lf 7047274535))) (node (node (lf 48932092846101) (lf 774708756574732316) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719529) (lf 7822203199355556839452) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311307415701) (lf 16375832692) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753462198504) (lf 17181491270) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 13221568645) (lf 3457291) (lf 1153055658985029712) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 963864884029186092) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 7379481348182792060968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008925627771322520) (lf 8707836055084459556872) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 42333143932933) (lf 3457353) (lf 42333143932933) (lf 42333143932933)) (node (lf 3020251173) (lf 1008918473160097859) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 7822239238048180518958) (lf 114912455598217) (lf 114912455598217)) (node (lf 141302345441489) (lf 108861181181966) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10268876933) (lf 3449251) (lf 10268876933) (lf 10268876933)) (node (lf 16443220117) (lf 7527136356769936703512) (lf 16443220117) (lf 16443220117)) (node (lf 100949364644899552838074382) (lf 698139315498287116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7047028777) (lf 127553416003606) (lf 7047028777) (lf 7047028777))) (node (node (lf 972878684850667668) (lf 89620667285532) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 918820091125661724) (lf 1548443) (lf 1548443)) (node (lf 47834326425623) (lf 1062940781927301158) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662549) (lf 17181769832) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 3440925) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 954858784151855150) (lf 1384489) (lf 1384489)) (node (lf 47833655336967) (lf 7896071247040891846696) (lf 47833655336967) (lf 47833655336967)) (node (lf 1728667) (lf 1153003977374351372) (lf 1728667) (lf 1728667))) (node (node (lf 3154239499) (lf 3473749) (lf 3154239499) (lf 3154239499)) (node (lf 1062952877763674252) (lf 6346382606463792283672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181295691) (lf 8265060175009817395246) (lf 7181295691) (lf 7181295691)) (node (lf 1990887) (lf 8781478919489890746382) (lf 1990887) (lf 1990887))) (node (node (lf 84023517546404981246148614) (lf 734172511369134104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 6346391615862070296604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 10403037198) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 107763280150566) (lf 7315693645) (lf 7315693645))) (node (node (lf 10478164998020038606860) (lf 783713201077731358) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 8264898036627138740254) (lf 12953559213) (lf 12953559213)) (node (lf 135804250415255) (lf 1044953871208480856) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 8560262117887677497380) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1106053) (lf 17248936127) (lf 9003056044246666379320) (lf 1106053)) (node (lf 8191210140077751713934) (lf 774711505823563816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564847) (lf 819741998834958366) (lf 1564847) (lf 1564847)) (node (lf 5973401673) (lf 81372987424776) (lf 5973401673) (lf 5973401673))) (node (node (lf 92919001325703) (lf 3326247) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 918841539252813888) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 7527091331768779194412) (lf 44535120453641) (lf 44535120453641)) (node (lf 1008927826794610844) (lf 1153012773467504652) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 663567) (lf 3490145) (lf 663567) (lf 663567)) (node (lf 3154485289) (lf 7379454317788934766616) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323595) (lf 900825483825446976) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241477) (lf 1153049057485979662) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026202252887867526) (lf 107212584894488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 7084324429206577840156) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 12348489755) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 129755526299716) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 1153049061109858372) (lf 1409359877)) (node (lf 11611218085) (lf 900814494413422636) (lf 11611218085) (lf 11611218085)) (node (lf 1630403) (lf 1008893184392675358) (lf 1630403) (lf 1630403)) (node (lf 123709622509769) (lf 7674728314962298044424) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476770955) (lf 3178821) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 954873077803057219) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485861384) (lf 7896125292435443646508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 12986944728738600517712) (lf 1153049057351761932) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46731190542357) (lf 3244397) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 7527055291976643887128) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 963882476215320652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927463) (lf 7969822183543728963604) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122774184073) (lf 878297595318222876) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 7527091322972686172188) (lf 12953526425) (lf 12953526425)) (node (lf 134705007206549) (lf 747687708499165220) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753327947984) (lf 130855843250256) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 9076843038133824847960) (lf 11074183301)) (node (lf 96218610196615) (lf 819750800632234030) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 7895990182247599030312) (lf 125907571875973) (lf 125907571875973)) (node (lf 778323) (lf 78074720927756) (lf 778323) (lf 778323))) (node (node (lf 112711552835723) (lf 3440973) (lf 112711552835723) (lf 112711552835723)) (node (lf 7315234853) (lf 116561319460942) (lf 7315234853) (lf 7315234853)) (node (lf 128107668971721) (lf 7527136368864564609070) (lf 128107668971721) (lf 128107668971721)) (node (lf 1153045214564942032) (lf 129751902421006) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14295474325) (lf 3219847) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675520901268) (lf 8265006119719660945432) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5436465229) (lf 747682759690207244) (lf 5436465229) (lf 5436465229)) (node (lf 15638241481) (lf 9076626829067826954262) (lf 15638241481) (lf 15638241481))) (node (node (lf 1269787) (lf 954848888547205148) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 954848888547295260) (lf 1466539) (lf 1466539)) (node (lf 103366625961301253300994070) (lf 891820488761327684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 17181818990) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 878307492667850806) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 7896107275837910876200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321749) (lf 107761535320076) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603750407) (lf 3424599) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154468879) (lf 7526974227183351070744) (lf 3154468879) (lf 3154468879)) (node (lf 15772246155) (lf 7896161322331974303790) (lf 15772246155) (lf 15772246155)) (node (lf 1925283) (lf 7969876223440722624526) (lf 1925283) (lf 1925283))) (node (node (lf 87421443301511) (lf 711652308504789016) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 7526983236581629083676) (lf 105015777091751) (lf 105015777091751)) (node (lf 102158438002440724053245970) (lf 891797947900542990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906726061) (lf 127554489745446) (lf 15906726061) (lf 15906726061))) (node (node (lf 990878240020267148) (lf 864777994168983582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 7379472335485979164702) (lf 12684992669) (lf 12684992669)) (node (lf 135804653068487) (lf 140753327317100) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 7969876236634862157862) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1597573) (lf 140753998954686) (lf 7674737355146901635140) (lf 1597573)) (node (lf 352291) (lf 878301994170105896) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 7379562407478526738462) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332287332377) (lf 101164197019656) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110511187370117) (lf 3424567) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335497) (lf 107215269249088) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 8264961094718503436332) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510338079) (lf 7969876222341210996748) (lf 6510338079) (lf 6510338079))) (node (node (lf 663561) (lf 3195235) (lf 663561) (lf 663561)) (node (lf 385065) (lf 8264898033328603856920) (lf 385065) (lf 385065)) (node (lf 121510062301381) (lf 918839882334961728) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676901) (lf 107762072190996) (lf 15906676901) (lf 15906676901))) (node (node (lf 13745439023113) (lf 963859940656201752) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 7822194192156302082076) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704738771155) (lf 13288128539) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040960209) (lf 17181474884) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 8560262136579375169606) (lf 2483134469)) (node (lf 15369314469) (lf 918828892922937388) (lf 15369314469) (lf 15369314469)) (node (lf 46734412161093) (lf 7084324435803647606824) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622493337) (lf 7674737322161552801800) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 1008916280780783688) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1008900880974069804) (lf 110514274869385) (lf 110514274869385)) (node (lf 1585320401457315920) (lf 82472901722126) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321931657363) (lf 3211631) (lf 86321931657363) (lf 86321931657363)) (node (lf 12013838485) (lf 8264925054926368129048) (lf 12013838485) (lf 12013838485)) (node (lf 61028197556295) (lf 738675560167014408) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577847527) (lf 1153040261795479572) (lf 16577847527) (lf 16577847527))) (node (node (lf 119307280507017) (lf 864780749122306076) (lf 119307280507017) (lf 119307280507017)) (node (lf 516157) (lf 7527136358968959959068) (lf 516157) (lf 516157)) (node (lf 9003002018649834406036) (lf 972867689868099620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 129756868477016) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 9076897081329353392216) (lf 1006706695)) (node (lf 100617059360903) (lf 900827139535339566) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 7527091329569755938856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 7969633027961332547596) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3408207) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 123151745400899) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 8265006131814288850990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 876647) (lf 6125057700878335901710) (lf 876647) (lf 876647))) (node (node (lf 30238650343447) (lf 3441021) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7822338305145354944536) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 936833944040112140) (lf 5436448841) (lf 5436448841)) (node (lf 7449976939) (lf 107763145932836) (lf 7449976939) (lf 7449976939))) (node (node (lf 1286299) (lf 963877533110681628) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 6420223629252828135454) (lf 1548349) (lf 1548349)) (node (lf 103367511432038389123694614) (lf 1062957274601717828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 107214598160438) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 963862685006020648) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6241820749) (lf 127552744914956) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911367) (lf 3211609) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810471) (lf 6198817661073102192664) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876069) (lf 7674737325460087685134) (lf 1876069) (lf 1876069))) (node (node (lf 118207768879239) (lf 783709902542848024) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418983) (lf 8264852999531353325596) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309215443) (lf 1062934733740933134) (lf 16309215443) (lf 16309215443)) (node (lf 15906480301) (lf 108863999754296) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302559) (lf 900806791725080606) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 9076798002144061571222) (lf 7305541231908302716936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 9002983976757023670310) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 1597575) (lf 2105537) (lf 7969930296323065118788) (lf 1597575)) (node (lf 1400995) (lf 963862685005709347) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 7896071241543333707806) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510288969) (lf 118756383326216) (lf 6510288969) (lf 6510288969))) (node (node (lf 900812293645844612) (lf 3473723) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521160357) (lf 963877535526600768) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 7822284272944942678060) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321431) (lf 7969885229540465754124) (lf 15101321431) (lf 15101321431))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 7527046284777389129752) (lf 532525) (lf 532525)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 9003074085041038983332) (lf 127553281785876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 48929945346057) (lf 734173611149213724) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511056563710617518104) (lf 7084333436405832597532) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 121510599237829) (lf 14496784472) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248919785) (lf 129755660517446) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 1153049061244076102) (lf 4630814725)) (node (lf 15369281669) (lf 954857689941966892) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 7895981175048344272936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8265118743802991411352) (lf 7969930263337716285448) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 42333143932939) (lf 3293511) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 7084369475098456277038) (lf 119310502125705) (lf 119310502125705)) (node (lf 141302345490641) (lf 90169483231246) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14295408787) (lf 3342703) (lf 14295408787) (lf 14295408787)) (node (lf 16443187365) (lf 819738700300075032) (lf 16443187365) (lf 16443187365)) (node (lf 100948774286038799349235726) (lf 936833943771676680) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781927) (lf 107762206408726) (lf 16577781927) (lf 16577781927))) (node (node (lf 119309428007061) (lf 900827138327379996) (lf 119309428007061) (lf 119309428007061)) (node (lf 11584834534455200006170) (lf 8265006121918684200988) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1761367) (lf 882796796832153638) (lf 1761367) (lf 1761367)) (node (lf 958579) (lf 17181638744) (lf 958579) (lf 958579)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 1153055660595642472) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 95668451000366) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 7379562412976084877352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827027) (lf 81373255860236) (lf 1827027) (lf 1827027))) (node (node (lf 918828892453707914) (lf 3342675) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812884109) (lf 1008922877850550356) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 8265042160611307880494) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990885) (lf 1153012773601722382) (lf 1990885) (lf 1990885))) (node (node (lf 47830836371475) (lf 3383707) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 963853888912998424) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432137) (lf 1071941932861472780) (lf 14027432137) (lf 14027432137)) (node (lf 16040943819) (lf 127554355527716) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286173) (lf 774708756708950046) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7527028273677414498334) (lf 4094009373) (lf 4094009373)) (node (lf 122610110881991) (lf 1044943975603830854) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913369) (lf 9076626836764408348708) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 963870381587324982) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575395639430) (lf 7379481350381815316524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6241755165) (lf 135249326424076) (lf 6241755165) (lf 6241755165))) (node (node (lf 95668115988618) (lf 3473755) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015105872015) (lf 7084261376612771282968) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047258149) (lf 7969930266636251168782) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782145171) (lf 864780748853870616) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 7084306414808068325404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 9932333076) (lf 1744981) (lf 1744981)) (node (lf 1648378493627318350) (lf 129754720993336) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10551960982613777399822) (lf 89620801503262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 7379481342685233922078) (lf 12953575607) (lf 12953575607)) (node (lf 1777753) (lf 6124958618387998687240) (lf 1777753) (lf 1777753)) (node (lf 208914994790460) (lf 9076680890955053170744) (lf 208914994790460) (lf 208914994790460)))))) (node (node (node (node (node (lf 548869) (lf 17249001695) (lf 9002983986652628320312) (lf 548869)) (node (lf 999886538786652302) (lf 954870333990141982) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348809) (lf 8559928836122088685576) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 4899282953) (lf 3227943) (lf 4899282953) (lf 4899282953)) (node (lf 3825541129) (lf 918839882200645667) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 8264925065921484406828) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832804045) (lf 7305658327697637818380) (lf 14832804045) (lf 14832804045))) (node (node (lf 5435940877) (lf 3408225) (lf 5435940877) (lf 5435940877)) (node (lf 1071952929991475342) (lf 6420223625954293252120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939107644646129676) (lf 963870381587415094) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6778560549) (lf 8781623034677966864398) (lf 6778560549) (lf 6778560549))) (node (node (lf 6715326495144419672198) (lf 918817891968114712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 8264898035527627112476) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 738675561106538518) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958119) (lf 114362363281476) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1597587) (lf 3195139) (lf 8781623064364780814404) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 864785697394393132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 7896125284738862252062) (lf 614467) (lf 614467)) (node (lf 123709622509781) (lf 7969741112153366380552) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 918844288233209928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 8265042159511796252716) (lf 57730333745161) (lf 57730333745161)) (node (lf 1826975) (lf 8781623033578455236620) (lf 1826975) (lf 1826975))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 6715398552731947221016) (lf 1466515) (lf 1466515)) (node (lf 8707800064226900869260) (lf 8265105220901695832128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927751) (lf 7305649324896429572116) (lf 7449927751) (lf 7449927751))) (node (node (lf 10330573028832560988180) (lf 878296495806578716) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719513) (lf 7895990175650529263644) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704738771093) (lf 16509747227) (lf 134704738771093) (lf 134704738771093)) (node (lf 130857723298000) (lf 118761215164496) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 10000375941) (lf 3522827) (lf 8707908156658962727000) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1008900885470511148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 7527055300772736909352) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 8781623031379431981064) (lf 778333) (lf 778333))) (node (node (lf 42334217805837) (lf 3539273) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 1008918479804039244) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 7896026214343152943150) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445746397716005191888) (lf 114358739402766) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14295441557) (lf 3506553) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 864774696573861912) (lf 16443023509) (lf 16443023509)) (node (lf 1712209) (lf 698140415009931276) (lf 1712209) (lf 1712209)) (node (lf 13282128667113555558440) (lf 130851950936086) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7969822186296669536392) (lf 85767142006812) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 7822338307344378200092) (lf 1564851) (lf 1564851)) (node (lf 52232641372183) (lf 1071947981182058534) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 135255768875116) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 4765048839) (lf 4765048839)) (node (lf 2751782949) (lf 954870335063883822) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 8265006128515753967656) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663131) (lf 90169349013516) (lf 1663131) (lf 1663131))) (node (node (lf 3154370575) (lf 3539285) (lf 3154370575) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 6420169582758764707864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 954858784151945262) (lf 5302214667) (lf 5302214667)) (node (lf 1892547) (lf 1153022669206519822) (lf 1892547) (lf 1892547))) (node (node (lf 87421443301523) (lf 702645109250031640) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 6420178592157042720796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 108862791794726) (lf 7315497005) (lf 7315497005))) (node (node (lf 85837127663780156267462668) (lf 819744752982736926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 6420241643651337650206) (lf 12953559197) (lf 12953559197)) (node (lf 135804116164807) (lf 1062977065811017832) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597337) (lf 8707836070477622345764) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138821) (lf 16577847487) (lf 9076843020541638803512) (lf 1138821)) (node (lf 1335331) (lf 878296496611885096) (lf 1335331) (lf 1335331)) (node (lf 1564831) (lf 7822239229252087496734) (lf 1564831) (lf 1564831)) (node (lf 48934106505241) (lf 82472499068936) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 110511187370119) (lf 3326251) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 105558351282211) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 819749695416352812) (lf 57730333745223) (lf 57730333745223)) (node (lf 1826911) (lf 7305739392490930634764) (lf 1826911) (lf 1826911))) (node (node (lf 106505) (lf 3514795) (lf 106505) (lf 106505)) (node (lf 4362461229) (lf 7527028270378879615000) (lf 4362461229) (lf 4362461229)) (node (lf 114912724082829) (lf 7822320312737077985344) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241445) (lf 82473304375316) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900678) (lf 954846689523949592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772715033) (lf 7379472334386467536924) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974708232082422267924) (lf 12349300792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911023) (lf 130855037943876) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7969930297422576746566) (lf 2483101701)) (node (lf 95119098552453) (lf 900814488306475052) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 8265096195010743402526) (lf 1663171) (lf 1663171)) (node (lf 123709622509721) (lf 7969876220142187741192) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624254603) (lf 3195205) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 12986944728738600517712) (lf 1153051256375050252) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 83418980732527781374738436) (lf 3309933) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606373) (lf 783709903281045528) (lf 12416606373) (lf 12416606373)) (node (lf 52232238784583) (lf 8265096220299510841420) (lf 52232238784583) (lf 52232238784583)) (node (lf 16577798375) (lf 8560117993903508357140) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094462613) (lf 819744752848519196) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416524441) (lf 7822239228152575868956) (lf 12416524441) (lf 12416524441)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 135253889826896) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 1153049062452035672) (lf 13221666949)) (node (lf 127005338443943) (lf 864786796906020910) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 8264925063722461151272) (lf 125908377247941) (lf 125908377247941)) (node (lf 778315) (lf 6051171644292049518604) (lf 778315) (lf 778315))) (node (node (lf 95118293049477) (lf 3457357) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 117658683621454) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013001) (lf 864786791201767470) (lf 119311039013001) (lf 119311039013001)) (node (lf 1153045214564909264) (lf 130851414065166) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 14295408773) (lf 3375485) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476094877844) (lf 7896107267041817853976) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 53331750412361) (lf 828747552983023628) (lf 53331750412361) (lf 53331750412361)) (node (lf 15638241449) (lf 1153040261929697302) (lf 15638241449) (lf 15638241449))) (node (node (lf 237595) (lf 954870333855924252) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 963856087936253980) (lf 1466523) (lf 1466523)) (node (lf 103367511432038939215151126) (lf 936856485035114564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 135256305746036) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 13355786375) (lf 13355786375)) (node (lf 3825541159) (lf 918834390481076278) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 8265042157312772997160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510321741) (lf 108861046964236) (lf 6510321741) (lf 6510321741))) (node (node (lf 43433863536647) (lf 3473751) (lf 43433863536647) (lf 43433863536647)) (node (lf 3154436111) (lf 7822122132363240767512) (lf 3154436111) (lf 3154436111)) (node (lf 1053954476615417994) (lf 8265096203806836424750) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990851) (lf 8560172033800502018062) (lf 1990851) (lf 1990851))) (node (node (lf 100615985504407) (lf 774708756306296856) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 711654508266242076) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 936833944174329870) (lf 14430150867) (lf 14430150867)) (node (lf 130307900154029) (lf 135251071254566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 990895282651873428) (lf 864780749256523806) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 7527046288075924013086) (lf 1564735) (lf 1564735)) (node (lf 135804116066455) (lf 5239505895649074839560) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825560) (lf 8560262118987189125158) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 1138823) (lf 140753462083774) (lf 7969885260326791331908) (lf 1138823)) (node (lf 417827) (lf 864783498371137576) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 7527136360068471586846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 5973385289) (lf 107761266884616) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261243017) (lf 3277113) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 954868679756505152) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 7379562415175108132908) (lf 57729796874309) (lf 57729796874309)) (node (lf 6376054863) (lf 8560172032700990390284) (lf 6376054863) (lf 6376054863))) (node (node (lf 1225023080049508360) (lf 3228003) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 532527) (lf 6420241640352802766872) (lf 532527) (lf 532527)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547845) (lf 108861583835156) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759301653) (lf 963853888912908312) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543145) (lf 7895981168451274506268) (lf 4362543145) (lf 4362543145)) (node (lf 119311307530389) (lf 13288824902) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248936169) (lf 114362497499206) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8707836089169320017990) (lf 4630618117)) (node (lf 125905424130181) (lf 918841537910636588) (lf 125905424130181) (lf 125905424130181)) (node (lf 42336097181701) (lf 7379472340983537303592) (lf 42336097181701) (lf 42336097181701)) (node (lf 119311307448473) (lf 7969885227341442498568) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 112155421147203) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 7896161321232462676012) (lf 119311039013063) (lf 119311039013063)) (node (lf 1585320401323098192) (lf 7305586271203111387150) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10268876947) (lf 3244399) (lf 10268876947) (lf 10268876947)) (node (lf 12685090981) (lf 7084369463003828371480) (lf 12685090981) (lf 12685090981)) (node (lf 61029271330887) (lf 828747552714588168) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040911047) (lf 90170020102166) (lf 16040911047) (lf 16040911047))) (node (node (lf 119309428007063) (lf 864776894858919964) (lf 119309428007063) (lf 119309428007063)) (node (lf 499739) (lf 864776895597117468) (lf 499739) (lf 499739)) (node (lf 9002984002601856041108) (lf 1044925283906158628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 130856380121176) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 1153055659521900632) (lf 1543577607)) (node (lf 127005875364007) (lf 918829992434565166) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 819747496393097256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810643) (lf 8559928838321111941132) (lf 1810643) (lf 1810643))) (node (node (lf 774704907278172292) (lf 3440975) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125901) (lf 963886874261880899) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 7527172397661583638574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 106994141370981130044981282) (lf 7305658328797149446158) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 7896125281440327368728) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 972862741059141644) (lf 6510223437) (lf 6510223437)) (node (lf 7315742763) (lf 108862657576996) (lf 7315742763) (lf 7315742763))) (node (node (lf 1302683) (lf 1008895937198424092) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 6715371534432717832222) (lf 4362575917) (lf 4362575917)) (node (lf 119311441748167) (lf 140750642962500) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969741127546529169444) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 954863187500105782) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 1008898681950814248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 761941) (lf 129751768203276) (lf 761941) (lf 761941))) (node (node (lf 783713206178758790) (lf 3359067) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 6346391613663047041048) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 864791189248278582) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315726437) (lf 7969885230639977381902) (lf 7315726437) (lf 7315726437))) (node (node (lf 118209782161559) (lf 819738698689306648) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 6346436651858344083484) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 1067481769849749676) (lf 114361557975096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551816850382935736334) (lf 900827138461597726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 8264916051025648255006) (lf 4228309039) (lf 4228309039)) (node (lf 9076770979996205891734) (lf 7969624018563054534664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 1153040263003439142) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 8560226106682844512324) (lf 1204363)) (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 8265006123018195828766) (lf 140750441906360) (lf 140750441906360)) (node (lf 53332287234073) (lf 127552476479496) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 1008911880586788928) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 1843423) (lf 1153030365653811212) (lf 1843423) (lf 1843423))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 532521) (lf 774702704026288152) (lf 532521) (lf 532521)) (node (lf 130305886822541) (lf 963875879145553984) (lf 130305886822541) (lf 130305886822541)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455))) (node (node (lf 48932092846103) (lf 711654507528044572) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526455) (lf 7379481341585722294300) (lf 12953526455) (lf 12953526455)) (node (lf 134705007239381) (lf 15570526312) (lf 134705007239381) (lf 134705007239381)) (node (lf 15906709713) (lf 130855172161606) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 8560262142076933308496) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 954857684640227372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 8264916056523206393896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008925627905638552) (lf 8560226073697495678984) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 3020136461) (lf 3342663) (lf 3020136461) (lf 3020136461)) (node (lf 15771984011) (lf 954875284275494988) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 7379517380278345973806) (lf 128106595147913) (lf 128106595147913)) (node (lf 123709890961617) (lf 91268994875406) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187349) (lf 7822239225953552613400) (lf 16443187349) (lf 16443187349)) (node (lf 100949364581849158054887438) (lf 1044920334828765192) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15503777959) (lf 108861718052886) (lf 15503777959) (lf 15503777959))) (node (node (lf 119309428007049) (lf 918823944650850332) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 900805692616146972) (lf 1564861) (lf 1564861)) (node (lf 65426915254343) (lf 891803996086911014) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679253) (lf 129757942218856) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 1153056760107286632) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 95662746656814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7527136365566029725736) (lf 1630279) (lf 1630279)) (node (lf 1827019) (lf 7231790286609372577804) (lf 1827019) (lf 1827019))) (node (node (lf 7527046286980775231620) (lf 3375445) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 1008923970718318659) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 918829986730311726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876163) (lf 7305739393590442262542) (lf 1876163) (lf 1876163))) (node (node (lf 47832446984211) (lf 89620398759960) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 7896161310237346398232) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 140747891376140) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458493610) (lf 135250937036836) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10478020865789331144716) (lf 774706001822973982) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499757) (lf 756691604051656734) (lf 499757) (lf 499757)) (node (lf 122610110881943) (lf 1062958374113345606) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913337) (lf 7969876235535350530084) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 7046766629) (lf 1008906383028650038) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 7527055302971760164908) (lf 1646665) (lf 1646665)) (node (lf 761885) (lf 17181016076) (lf 761885) (lf 761885))) (node (node (lf 95668115988614) (lf 3490139) (lf 95668115988614) (lf 95668115988614)) (node (lf 131404458746023) (lf 7526983234382605828120) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693637) (lf 8560226076996030562318) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985488007) (lf 864774695835664408) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7379454319987958022172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 738675560972320788) (lf 46734814781461) (lf 46734814781461)) (node (lf 1648378493627318318) (lf 130854232637496) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 86441664369572064459407374) (lf 86866653634590) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 7527055295275178770462) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348821) (lf 6789041405042750504968) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914994659388) (lf 7969885253729721565240) (lf 208914994659388) (lf 208914994659388)))))) (node (node (node (node (node (lf 548883) (lf 17249001663) (lf 9076770962947600744504) (lf 548883)) (node (lf 999903581552459926) (lf 963857187447791646) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564855) (lf 7084369466302363254814) (lf 1564855) (lf 1564855)) (node (lf 6510288983) (lf 8781289765007005958152) (lf 6510288983) (lf 6510288983))) (node (node (lf 40134926082057) (lf 3260711) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046897705) (lf 918839888039215168) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852103) (lf 7084369473998944649260) (lf 48933703852103) (lf 48933703852103)) (node (lf 14832803997) (lf 7969741114352389636108) (lf 14832803997) (lf 14832803997))) (node (node (lf 122889) (lf 3440993) (lf 122889) (lf 122889)) (node (lf 1071961176664260750) (lf 6715371531134182948888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114897932) (lf 1008906378532208694) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906709733) (lf 9002983963562884136974) (lf 15906709733) (lf 15906709733))) (node (node (lf 7895918115861830975622) (lf 918841536568459288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558569) (lf 6420241642551826022428) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 11007123492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 118760409858116) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 9002983993249698086980) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 864785690951942188) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 680003) (lf 954849988058923038) (lf 680003) (lf 680003)) (node (lf 119311441764553) (lf 8560117987306438590472) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 80396297311661228071944203) (lf 3522881) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8560118005452542083208) (lf 109956397858883) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 918828887218683948) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1843297) (lf 9002983962463372509196) (lf 1843297) (lf 1843297))) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (node (lf 1990835) (lf 7084333434206809341976) (lf 1990835) (lf 1990835)) (node (lf 8707854109071898132620) (lf 918844280381472840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927719) (lf 7231952420594004721684) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573028832560988168) (lf 783715955829489692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107875993) (lf 8264925057125391384604) (lf 101717107875993) (lf 101717107875993)) (node (lf 134705007206597) (lf 16510050422) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753462198480) (lf 127557308317776) (lf 140753462198480) (lf 140753462198480)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 8781695132953935151192) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1008900880973979692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 783718699374067752) (lf 125908377215173) (lf 125908377215173)) (node (lf 761939) (lf 1153040260990173192) (lf 761939) (lf 761939))) (node (node (lf 95118293049483) (lf 3375437) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009381) (lf 116553870327843) (lf 4094009381) (lf 4094009381)) (node (lf 119310502109321) (lf 8264961095818015064110) (lf 119310502109321) (lf 119310502109321)) (node (lf 1013431976714764496) (lf 118756785979406) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10537312389) (lf 3539321) (lf 10537312389) (lf 10537312389)) (node (lf 846777896962130068) (lf 7822284261949826400280) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 44535523156041) (lf 10403020812) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638257865) (lf 135249997512726) (lf 15638257865) (lf 15638257865))) (node (node (lf 972878684850667656) (lf 107212853329948) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 7896125283639350624284) (lf 1564843) (lf 1564843)) (node (lf 65426780905495) (lf 1044936279022436408) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615636) (lf 17181802604) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 963865988708352046) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834057990151) (lf 900812289685913640) (lf 47834057990151) (lf 47834057990151)) (node (lf 999920077649821850) (lf 91268860657676) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5301854223) (lf 3359063) (lf 5301854223) (lf 5301854223)) (node (lf 1062952877763625100) (lf 6715317487938654404632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 963865983540903982) (lf 15772262603) (lf 15772262603)) (node (lf 1892515) (lf 7305793436785970806798) (lf 1892515) (lf 1892515))) (node (node (lf 100615582834835) (lf 878287699444989976) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 6715326497336932417564) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718232147) (lf 747682759824424974) (lf 7718232147) (lf 7718232147)) (node (lf 13429720636300764741676) (lf 114360350015526) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 121506572181645) (lf 819741998096760862) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548461) (lf 6715389548831227346974) (lf 1548461) (lf 1548461)) (node (lf 118211661586583) (lf 1071986464089030764) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597305) (lf 1153040262869221412) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204357) (lf 140753999085790) (lf 9076897063737167347768) (lf 1204357)) (node (lf 303139) (lf 783718705078321192) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7896026205547059920926) (lf 1581121) (lf 1581121)) (node (lf 5973401625) (lf 90169080578056) (lf 5973401625) (lf 5973401625))) (node (node (lf 110512261111943) (lf 3309875) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 105564055650368) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 7822239236948668891180) (lf 48933166964745) (lf 48933166964745)) (node (lf 6510338135) (lf 7969822179145682452492) (lf 6510338135) (lf 6510338135))) (node (node (lf 5435924489) (lf 3539297) (lf 5435924489) (lf 5435924489)) (node (lf 385069) (lf 7822176175558769311768) (lf 385069) (lf 385069)) (node (lf 112713566560397) (lf 7896107289032050409536) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551422750854) (lf 954870333587488792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 7527046286976412385308) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 13153894427) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040960233) (lf 134153572876356) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8560226107782356140102) (lf 4630585349)) (node (lf 125905692598437) (lf 900827139401121836) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 119311441666201) (lf 8560172030501967134728) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476787339) (lf 3260741) (lf 11476787339) (lf 11476787339)) (node (lf 3154468875) (lf 963880277192015939) (lf 3154468875) (lf 3154468875)) (node (lf 119310502125765) (lf 954857684640317484) (lf 119310502125765) (lf 119310502125765)) (node (lf 1585320401457348696) (lf 81373390077966) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10182981044251920580612) (lf 3342701) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416606357) (lf 7822203197156533583896) (lf 12416606357) (lf 12416606357)) (node (lf 61028331806791) (lf 698134917183275016) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638257863) (lf 7969885233938512265236) (lf 15638257863) (lf 15638257863))) (node (node (lf 119307280507029) (lf 819740898585133084) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288604825) (lf 8264961085922410414108) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406084) (lf 882795697320525860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 17181573200) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 1153051261475323992) (lf 13221798021)) (node (lf 100616656707719) (lf 864786790463569966) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 7084369471799921393704) (lf 117111747289221) (lf 117111747289221)) (node (lf 680011) (lf 7231763265011608305676) (lf 680011) (lf 680011))) (node (node (lf 112710479093893) (lf 3490125) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403915789) (lf 117653516173379) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 7822284274044454305838) (lf 128107132035209) (lf 128107132035209)) (node (lf 1153045214430691536) (lf 135249460641806) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675118133396) (lf 8265042148516679974936) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5436465225) (lf 882790748511567884) (lf 5436465225) (lf 5436465225)) (node (lf 15638012073) (lf 91270471270436) (lf 15638012073) (lf 15638012073))) (node (node (lf 253979) (lf 963859940924637212) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 7896161312436369653788) (lf 1400987) (lf 1400987)) (node (lf 103367511405016791359471638) (lf 972885282054144068) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880247) (lf 17181868148) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 10134610055) (lf 10134610055)) (node (lf 2751782921) (lf 918834384642531382) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 7896125290236420390952) (lf 127008023060679) (lf 127008023060679)) (node (lf 794717) (lf 114358605185036) (lf 794717) (lf 794717))) (node (node (lf 43433863667727) (lf 3490135) (lf 43433863667727) (lf 43433863667727)) (node (lf 7449468967) (lf 7895909108658213191704) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 8265105211006091182126) (lf 1679437) (lf 1679437)) (node (lf 1990819) (lf 9002893891570336563214) (lf 1990819) (lf 1990819))) (node (node (lf 118208171548823) (lf 774702703288090648) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7822131141761518780444) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 972862741193359374) (lf 16309199059) (lf 16309199059)) (node (lf 15906676941) (lf 17181229094) (lf 15906676941) (lf 15906676941))) (node (node (lf 990895282651873420) (lf 864777994370547742) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 774706002561171486) (lf 4362592311) (lf 4362592311)) (node (lf 9076798002144061571270) (lf 76974940848136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 8707836071577133973542) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1204359) (lf 135255903944894) (lf 8560181070686570725444) (lf 1204359)) (node (lf 1351843) (lf 878307491728326696) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 864777995108745246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 48933972287513) (lf 108860778528776) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 756688309476966532) (lf 3359035) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402121) (lf 954870336271843392) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 7527136367765052981292) (lf 44535120437257) (lf 44535120437257)) (node (lf 6376054815) (lf 8707745985290935238668) (lf 6376054815) (lf 6376054815))) (node (node (lf 1543675923) (lf 3260771) (lf 1543675923) (lf 1543675923)) (node (lf 4362444841) (lf 6715389545532692463640) (lf 4362444841) (lf 4362444841)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547813) (lf 114359142055956) (lf 16443547813) (lf 16443547813))) (node (node (lf 48929945346069) (lf 1008889885857701912) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 8264916049926136627228) (lf 4362543129) (lf 4362543129)) (node (lf 134704470319301) (lf 13959913552) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040927441) (lf 118760544075846) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 9002983994349209714758) (lf 2483200005)) (node (lf 11611185285) (lf 94568939372588) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943860034904130) (lf 7527046293573482151976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709622395033) (lf 8560181037701221892104) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1946263563) (lf 3211591) (lf 1946263563) (lf 1946263563)) (node (lf 15772000427) (lf 112163272900684) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 8265096202707324796972) (lf 128107132035271) (lf 128107132035271)) (node (lf 123710025179345) (lf 7674521152677973508110) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10537312403) (lf 3285391) (lf 10537312403) (lf 10537312403)) (node (lf 12685090965) (lf 7379517368183718068248) (lf 12685090965) (lf 12685090965)) (node (lf 61028197523471) (lf 882790748243132424) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911015) (lf 91269531746326) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094446217) (lf 878307490923020316) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 7822284264148849655836) (lf 516147) (lf 516147)) (node (lf 9003002017000365523092) (lf 1062939682415673380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019665060905138) (lf 134154915053656) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 1153056759033544792) (lf 2617319431)) (node (lf 127005338427527) (lf 918829986596020270) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 7896026211044618059816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810635) (lf 8707502790911056789516) (lf 1810635) (lf 1810635))) (node (node (lf 918820095354028164) (lf 3457359) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812884133) (lf 963886881576763476) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 900815588220796974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892581) (lf 7674593210272011567118) (lf 1892581) (lf 1892581))) (node (node (lf 47830433718279) (lf 3506557) (lf 47830433718279) (lf 47830433718279)) (node (lf 65424767508503) (lf 8265060162915189489688) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 1044920335097200652) (lf 6510223433) (lf 6510223433)) (node (lf 16040960235) (lf 114360215797796) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 1008892084880957468) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 7084306415907579953182) (lf 4362575901) (lf 4362575901)) (node (lf 135804250415315) (lf 936857584546742342) (lf 135804250415315) (lf 135804250415315)) (node (lf 1112522164304265398) (lf 8560036937906308562980) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 954863182198366262) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 6715398563727063498796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6241820701) (lf 130851279847436) (lf 6241820701) (lf 6241820701))) (node (node (lf 86871016292486) (lf 3391835) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403384971431) (lf 6420178589958019465240) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 7822284278442500816950) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852597349) (lf 8560181040999756775438) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615985488019) (lf 819744752580083736) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 6420223628153316507676) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 140747018035214) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 118759604551736) (lf 1957999) (lf 1957999))) (node (node (lf 10551960965571011592206) (lf 918821190502998046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 6715398556030482104350) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061472918) (lf 1152998479547695112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852630077) (lf 7305793459875714990136) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1335435) (lf 17248821441) (lf 1153035866970128452) (lf 1335435)) (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7896107270340352737310) (lf 1597507) (lf 1597507)) (node (lf 6510288921) (lf 135249057988616) (lf 6510288921) (lf 6510288921))) (node (node (lf 900812294652502150) (lf 3375425) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521160329) (lf 1008911876090257472) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101321375) (lf 1153035863212032012) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7822194189957278826520) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1008911876090347584) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944167) (lf 134150351650836) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759285257) (lf 878288799225069596) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 7527055294175667142684) (lf 12416639145) (lf 12416639145)) (node (lf 121510599237781) (lf 15838961772) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248919761) (lf 134153707094086) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 8781623070961850581072) (lf 10000343173)) (node (lf 1368103) (lf 954870334929666092) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 6715398561528040243240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 977398781112287384) (lf 1153035862943596552) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 5167620109) (lf 3375433) (lf 5167620109) (lf 5167620109)) (node (lf 8633859947400709554314) (lf 963882476215304259) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 7527091332868290822190) (lf 119311039013061) (lf 119311039013061)) (node (lf 141302345474265) (lf 101164599672846) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10537345173) (lf 3252619) (lf 10537345173) (lf 10537345173)) (node (lf 12684927125) (lf 8264961083723387158552) (lf 12684927125) (lf 12684927125)) (node (lf 100949364644900102929465358) (lf 1062934733338279944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908841) (lf 114359276273686) (lf 1908841) (lf 1908841))) (node (node (lf 828746454143238280) (lf 918820090991370268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 7896107269240841109532) (lf 1548467) (lf 1548467)) (node (lf 48934106488855) (lf 936839992360697894) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 130857453863016) (lf 958565) (lf 958565)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 1153056760912593012) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 107214061289518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 864783492666884136) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826971) (lf 1153002877862707212) (lf 1826971) (lf 1826971))) (node (node (lf 918828892453707908) (lf 3391829) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877763674276) (lf 5829873772398985314328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 7822338317239982850094) (lf 1663051) (lf 1663051)) (node (lf 1876131) (lf 7674674275065304383502) (lf 1876131) (lf 1876131))) (node (node (lf 47830836371463) (lf 89620801413150) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855654) (lf 8265096191712208519192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 698139315632504846) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 17181212708) (lf 1941613) (lf 1941613))) (node (node (lf 10478164980977407000588) (lf 878296495940796446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499741) (lf 7822176178857304195102) (lf 499741) (lf 499741)) (node (lf 135804250415303) (lf 1071965573368102982) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 7969885242734605287460) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1677795333) (lf 3326245) (lf 1677795333) (lf 1677795333)) (node (lf 31338833158153) (lf 1008913531129298998) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 783720898397323308) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305045) (lf 7969732107153134878732) (lf 15101305045) (lf 15101305045))) (node (node (lf 783713206178758790) (lf 3539291) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 711652309242986520) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 918834384776822838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693605) (lf 1153035863346249742) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171532423) (lf 878307490654584856) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 7527028272577902870556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610181) (lf 882790749048438804) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503516619794991923246) (lf 135252279214136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 105014031999119) (lf 107212987547678) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 783713201815928862) (lf 12953575583) (lf 12953575583)) (node (lf 48934106603593) (lf 7231763262812585050120) (lf 48934106603593) (lf 48934106603593)) (node (lf 208914457788476) (lf 8560181064089500958776) (lf 208914457788476) (lf 208914457788476)))))))
set_option maxRecDepth 524288 in
private def p35952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11628edc2ed0489476617480fea3af24743a251d5881a474e3528206a3a3435c45b45dd920222222ecc5dd0bb2199a8e7d157123947361778244a3971ba43e345f788421c042bf843c8beb17d432d85f6a1f701e487d51c98c52471e2b685f2a38b1ebc38a86f0a36f160421e51618e2a16848b04911885224421aec35d236d20fe480883ea38706cc034809c87031ce4036847886ff0dfc1e28380a38300f48c951bf8e121d428a6c20f229946f619387c6a36f08448db51bb880242fa8dcc00f001606128dbc72300c2091a239c42b08e546d614f84d1013d46ce039847686a308c40a6834d86a20efc1a651b18cfe1a6c36350d580f243528d7c16f0d4617ca8d6c1410d0e16ca8d5c5df08e5063620388128313063400b81889eb746ac8d68f5b04fe3de28d6c28305163d428d5ce1d1c260a0470751a98cfe18c436351a7819242328d2c5990ccd468e05480d484130f0c1de869f04110986202840904c146862018378a33f046c0c3519d90321b32576c61115d9249644e8924844b083c01982cf0449466e0a5834aa3331d5c3ba5197815203e28cac0a901e9464e05480d8a323206c20c50ad83aa42b4333518f8432463639d8260a3170ff487446cf81f20ad405482e48d9b1b3c32986cc9127250c449518988521c5422d86870b5a41a28c3c2df05ce0ad406b41ef83a607ba8c2c69f0d8d460e05480d6a30307640e980d6a2ff15bc3db517d815203da8bdc21b056a009a8bcc0190de1414e3948469884611a2803d0530fce1f948035053a01e1fac829517788460194235517586460f428b9c7dd0fb6400a8b8c2190e6e1bc28b7c1230bb215e28b6c2930e6e01ac12e487790ee45ae4a5883ca2d3164433351678e8a09148b2c0fd123922d645a89491075458e2c3895311c3250c47051618852131c0218458a2bf1bc43d98666a2bb0e441cb8cf0929f083c86682289063253c41889050d5d25064a987ef106720cc4a0515b8cde1fe221dc42108753976019803b1cb9456643a9157929222d28aad1551ed609947ad515584fa09c47a75153841e08928a8c0690131453e21086f9092a10ea3d8c7b10ccd453637d8037044d452e15980af01e945268a4811102063b128a4ce4b021639ba8a3c11b029d4516270866d09fd450e0b786a30415037e352840d1029036e06d800d01bd42162029084a2831a142208522a27f1a843ea8812a27b20441b78308a277073c1fb815303f144e60e783f901de07ea89bc3dd0eca1ffa324c90b121a2292103c1d5040d141e34e91368a0314043248506a26f207489ac40110291076868886e88370734357858303c1028620e83bd0835027e050800b013d44ce0268454904f15d401280170be617c439c8476904b00244138824a2631d6c276447b80ee11ea42cc94310b111ee21585ed0e7211ea897c40b102d44b63858452a25708641b6829504bd44a637d8224a24f1fac75f487f885621fa428c407102120b62d2863c8b4f20b442845978b2e169c3335125815e0bd407a512386560f42890c6850a4d447e191837aa23b046c0c54895926e225288dc429042e013c01351198ada199a88bc4b1221524c64a489309aeb35d43335115a222247a889c719009e115a458c901116144464a58876a21f1ebc3eb510d896e442e397910890ff178425a8478905f20bc43f4853905e214a059c1d9016511d62158474a21310ac23b51078e6a441639e8302a1f710ac87d422d845a009a41cc8730d6220e448750eb8d261a64659486ba1d621aa881c53b220320d443850ff84c21cdc87ec73b102d43ee39e8476a1f31cec12f50f78432098287ac121030943ce08d8184a1e3156436348678d06219a877c3eb03d943b634886710a761ac4468c8d121d7256c4814139829204e401350e985660c1a0f6c68703d9439e34285b0a1cb10ac23d50e388561cf423d50e184321cf413050df8ada16da86ec81910363462867c1d3219d436e4ad88d0915f04bc457884f926e213a495c93f125543663d787c6a1af252c45650d58e7a097a473c95b11cd235e4308904906b20d446b50d3a0f62412477c90d11dd434641988eaa19f0f940f750cd9162240443e48f3915a252c479506d8d1241b2865c16f038d4326456894b123d431e0ea81d901ed43161598302a18720dc4ab50c187c6104a85fc3ab20e142f606781eea177086c10e83d0a1730acc17150b780ce026c00680f6a16b425420850b3914221864a88860a16308ac1f382dca15f03cc10450ad8246081a855c42d085e199a854c50d0ccd429e2b285cca14b034411b82e4a1470e3c7bb50a1865a426a84fc1270f7216ca84ec32321370acc1f383d0a133073433e81e0a12f0dc440b5095a0f62282849c5cd0ac6199a848c3e9211f04fc834508d87d207ba845c67d0ff942260a281c8a10f0e5c3078f76a10b07540b6820692231c5422c488190ea03f64a4888081f703ec00a80fc914f20e445348239046244436a50838236009a840c1d5041141fe2b685b2a0fb08c4153507b92a2253a83cc89f20ef256c4355075816a0b8a839c3a920e30f84209506f87ce0b7a836c1d301a6219e1f581ee906f20dc433506b8d221ac20f6c1d3028207b2834c1d303d9419e0e6867107ae0782832c1cf0d260fcc0fc5063812a072235ac4e70a411ace35a86450d6541863ae83cf0ccd) (ReplayFast.packedGroup 6 0xd1a937c2bb0de147468e89204a4db16b422d526b81560afa934c26d1201499e1ff8418a29f13dc8a744398b0210e2932c40707a1498e430906686d30da40c551f780c247da930c03d012d497e44c885ea4bb1cd4872525b8cfe16c28a2c05d228945968b291c4a4b3103492bc6a5210149561a9818aa4a704ec0925173806a45ca928c7010879493e0ac846aa49b0bb4122524b808649263858456a48f1cb43a8524587ca41a2921c3ff040549061aa91a49fb30c940924fd7852e01ac04d4fd39fae3f641388fd29eab3d5423f8f52a47f4744235523d8b62198429142058d4a081291cc5ad122148ce036847492b701b44ad40b389d202ca917c91f244543268649222a2cb45949115203a4461be401c891f21ae10f25a6c6070c3e2d328edc72108d1471602e82ed0e4609128d2d0530bbb17748f0517389f2453a45ec8bd20a5459e3888456a28b48f439482ed117944f634f9080a253207405050ff8d0607aa45ec8bd111609127ebc28704da3f5a85ec73704b942be4278008a11b1cf423c495b8e5e11e20b1c19702c5106e338841a92a342ac8d24949880e44f249ec1d3211924de391916692331bd49174917843243fa48ac4292471243602b91da921710a48e2490180ca480a47fc7d922e523f6107912891f715248a241e1839a07820fac1cf03e907ee0e781fa91f31a2485e4223841e088a114c20f045108861078220844f083c11341e3839a078a0f2c1cd03c907760e681dc83bf07340ef4437884210da21cc421087110fe210843e83fb073c0fe41f9839e07e20fbc1cf03ed11ae211846a848b084412242438422090a47bc409215d11b6211846c9153126491940a79152029a439c8a910e521a6454886890bb22a442e488f921a223a467c90d1215227648688ce90b7243442d42b1913a0ac2415c901105522ee48088ba905324f441448cd927a2332461c93d1185212e49e884a911b2544446484392a2210a464c951119122664ad88989123256c4484845926e2112410c94910411b5648c86d491eb245c36a48db922a1b52328c8ff0ca1236647c8650913723ec328489991ea1942447c8fd0ca1223647b86508ad7236c2b5484591b215aa1ddc89b0775210e44c83ba8643223c19042b1911a0ac2053c845014d20a642180a6801320a4004482190420022415c82b001148f639480650a6211a28fec1d323f9481602f9204a4771a0c8c251b18c4a46c28dac1bd2369478603291e0870310ac1c051b3885646ca130c21904c145b610c916c844b1bfc112516f885e45ba829c06520a5397601b8e5ca28707548a15131885a44c289cc69922714536140914ca26710a489950c187fa4302896c429225921fe03b887ea24b01c4892486783a6219a092c1d702490afe10d82be84bb086412e425b8432096a276c42d09d907a60e981e883d7074c0f541f183a607c211ec2170479096610c825888ab10a422a445b8852116a23cc42b08f115e62178578840b0754102420b83aa082a101c1d50405422e1ef908a88af10a422b44538852114a87cc07521f1486639c9218a25701d4895513f880e44fa870c07921c1444e21491129da7017c0328ed2a473145c22b42e782ca009a170c2e107820b9a91bc4b3221148d603690e4a36f12648db5233807246da8b3c27122cd47be036909d8e6a442217ec71123dd0bde201909c84bf0a4c035821922da1cdc17b82fd04bd48c603582931249222e44e888aa45f0a1c3a251f784ea47da916c6550bdd097e12f836786ce0f428b3c21105de459a915d1650e8923ae32888eb0b9948a600680f8a1f308641bb90f8a44f473c3a2436f84320dbc39d825aa34f1a248d34925843224928d5c7392355489648288df92a2237a8dbc4210df246da8e6c423239946963d88667024615e2871c07921c516a62d491a4887b108421e42478422091a8fbc2110e4647da911c6f90e89463603a821906ee4632910c70f21b1487e01581a1011147362df846a928708448e648eb91d6250c47c521d80e6439290dc6f923cb1c7c3a249258e764792420c9251081483e45680888bd706dc90745e58bd6179248dc88b0daa227448d45958b2a199a90cc42b00ee17b423c52178d0a16ca4a5c72f08ef10ac0368476927f1d4c3bf4929929624a249ac93f1269485616686fd09fa47d2909c01d01fd48460dc920f807e027249dc77f1116227449d51dd8e164772906c81924171a7436551dd8b46477244bc95b112e0eea8c8c401232148261f3834ea3b7084413791daa40f222c44e893b0ef94816392853708d1480e1aa91e0a40306e401f8098a3ff10ac39784bd08ed435610c90d48b7306ac04e45b58b6a19542dc4459885211628fec68703d547ee40d80a0a3f30fec1bc83bf082547a63988297099247a20b1c0390b02045c21e8163115621564a48854a3ef0d5412351ef885201248f74337866e0cbc1e851f58ea61d9a8f9c11702c547c617480f88bbb177445d51ef8a3a115a28dc51b0a1e199a2f2c5e50ccd0dd6350881486e70dcc1ba83d09227252c48986d4a3db086412f51eb8e5e12c48f4c70b0ea1479e20583d0a3cb0dbc12f51e3884200bc21e511d835a44728eec42923b945ae430886c915b45ac45645f7805e17da2d5c5ab0f8d477602691dca3c308443948246a2571cc489551df881a1a9440951dd898a)) (q (ReplayFast.packedGroup 6 0x1d1448e9157281950461658d48a81f010469781d903aa041c07b8d40a81b10ac6a88483240a431c6a0540b82aa07da97dc73d00f24beaa04c24b049a4392a03c0c503c550160a283ad0389500e3b4876f0de15006217842b0be14ffe33790b50ffd4ff63ad8666a7f7086c10c8300888b156c22284dca7f305e40bf8026a7ef17d42fc856d0c854fd62b686270b614fce15c8306a7e310a42168520a7df10143518181040d4fb626e84d50e5e43929f5c671205d4fa629d93e7906a23b29f2c6a302de081a9f1c79506054f86338902f11ae1aba9efc5510d224f76338902f27b7235c35853d981ce15440fd93d790d61aca237c74708de134a9eac0cf03e14f4e330865d0be54f460fd93cf90d61aba9e6c629277140be1ed80bd03c538f680e8e3d090a40ba9e5c24906094f269778666a78f04fc1a6430980e617e2182c309078e0c129e2c14123f944de3369136a73f0fa49cf533d8cda4cf489b53c390324f063c493b6a77f206436453bd8d0648329ddc0270dd613b29d1c7d527454ee60a085b08fdb1cfc3f653b7881620529dac68321214ece09390fea763100440e93a8a75f1cec12d53ad816a07a29d5c3af23f5224e34183e520d2100440e869d1126105a9d4c3e10756105a9d3c07104b14e9690c908d06f54e8e0ba837ca7431a74364539f827e07a29cec71304794d2e093934aa737047c9ccc7b30af14e5e1b6807521e54e561f08416a7272504845539187ca4642905c81d24153b960748ee4a71f1574340920ca71b206c409531b8cfe4c6a9c5c12703d14e261248302a70f19ac30886aaa70b18643f753838c22162a9c0c7650cf220029bfc679226d4df62708502a6f718043e087eea6f323842c5537784a646829bac7cf0fa64dce3b8876b0de14dc63dc908aa6df2564995536d8802104a9b5c32306954da632e8526a6cf1c4422c5365849e0de298cc6750fde4c643fe53638b66198429341338d06219c8348045018e04cc013489383761b220fec3f70d2e05843e581fd06c2224c43753618c5a1b329afc71508ad4d7639b825aa63b1a7498e535b8f12102c1818071060d04962b88124a6b321a44725357a0f61ff29aac3e308314d4e1ef867d0ebe1ffa9a8c13f06954d3e1158348a69b15b42f8534b8f720d2a1afc24106bd4d2634d862d0d914d1e270853ea68b05141a5534380e2009a9a0c3e3265d4cfe1f19190a67b255c46786aaa67741ec8ad531585324c5299cd1010a7d4cde34f9084a66b181c35953338e7211ca998c34f07960b7a0f2c0b503c94cbe200881d08314cb633a87c10ff94cae3e0908aa653052c834532791c2161a992c5930ccd4c8e22f85d0a6431a0c922531b8d364c6a98bd31709fd4c7e319931d8cfe1b2298dc6250d914c664198952a62f2334432531580820272989c73908ed227644e89568feb254c41987f4a62313b4333530f92aa2334281530d90c2215a961c3fb073a41c2867c2490601256e41a853a916b1a0c86748298d0607ba412c07708e9139602b848f0e52022445a846a87771c14961435b808208f21acc27925850b1e16184bd02ea0272161c4bd12b505761078423107a20ec88880fd22ae454c8f0846908d60b1c161835b06b205741dd882509ca20a2841c06f21054c2e3948244a4f301c493c521380de484c0c753098e464c1e37d8744a60b1a74409530380e64272456c02b243e22b48db52518b0a4942980c719097e245285ec07121794bfe023823c8bb71c642ed527f8e0a49fa97ec6a321014bee38c804f252d4be612e82f723d94bde47485c8a5eb012422a52f38df64b0a978c719009e116a977c0ad22614bb64508410a5d700bc04452e98e421d12973c6fb0e3e4a2c96151e58df64792972c5e1095e42322edc04f08b117562ed85d50ccd213e4278226a5c712b448a52db8df24b6a970c5a322654b7e38584c112294b760279298a473013491c49158092245296dc43d087619cc2b292d98a06233444d529985224a624a1c72712854b5e03b910aa5ab1c1421d44b78e5e12da969c4e70eb94b46191837c909f213c097529d8b024a72967c70b098a1d42966c70d0ea112de25b91b2a59701ac04e52c989121d12963c1b322a14a26944843aa58b019c054927aa58700cc1649152a58300e411351c389a2010414e91c2a57f01841aa8246a57b178491952bb8646100c1be52b98ca617ca95bc6d704794ad61f390b8a56705a409252b180d206c404e52af853a01040359298a55b1c3411e52ab8e7a48da954c65b0d8d4a9e01d870525464a96459882f044d4a8e2c0843ca513435c94452a184fa126494e529f8e464a0294ec70522a6433421e529ba51623f294cc7310e1a4a5e8f6825d05ee08f294ac3c705c54a4e02184c301354a4638c823ca51f01a40d88096a51b1bec945d1112513247c3a2528780da12f404d487b80da47fa427c84f10f5315e1c2837f06aa315a942c13f25070fa43449068a50300ec37d8745123e435c888843b22a613bc16091c0a4ff00ec11351658e464592295c72304ee0912292c5250cae14aa92ac0fd24f6478400e9254a4fb1ca403282ef0a5e22f221cc039087149ee394806501fa47c4122527985fe1cdc87b50bd85fe42f2864d0c922e515de2bb87b5024916562cf8594a39b018c8e6527787f6105293ac6af24e7223448252718646) (q (ReplayFast.packedGroup 6 0x12c46998d3f1a61350644082249a7f34bc0218d910cb219940218529059a13f46a084cd213a328469f8d439b2a120c6ce4d418222365a69fc041007e350439591bf007e01041e183cd1a9534be0148665078619641e68d2f0086010401f85291a9e36dc6a48d431a7e355c3958d410f2e374c6a284d1237e352e14f83469a8b350c6a786590cc635542d88581195135061e183cd069d34fe37e827d11fa21f488888b1123e453c8db8d531aaa133484e8d5109064ba2699c10d1a8d29660ec81d514a70bfc07f49399272013c0218d32927334dc0208dae89630f3c1e484b1218e0c1a42ac8bb127113ce0eb81d50322067c0c98dad1b0a0db40c244c18d264f42258c4b1020607640ea80ff1ac512c627980c5098236846db86590cbe199433190610052352469786ff04f6454c43a80fd14a612c46a58057128512c63a98d490dfe00a413d915310f224ac3b39111123e21d442a820f0022004c52c8d570e620a5469f8d4f1ba6108425888230f5a1d3437844b18e4a354425b84b09a7f0f0c1e6804d068d296638f874508fa127424884a51a9e35446aa804d25ca42348708d431a8a16ec1a98055032647ca529c3c3079e0b8c0ec81d51b9230ba279cd470cb2199406280430a520f0c1e782e3098236846db81d903aa13cc529822510f224ac90a810301ea35a2529c04303b207546d784fd18fa0bc407a8d6489e7010c1318a531b5e13f463e82ef09e636aa529c263008609f41328a5309fa37445198dba94a70c4c63e4a338e620972260c6590cca07640eb911b0a52031402083c3079e0b8c118940f03b2075416684c109fa31f427980ff1b8913ce32f83c921fa0972260c10d1a6d12c60838d40818b0f0c1e782e30cca075c1e4865903b212c42798217043e446c26080270a5210ac51980c5059a35346ad8d4f1aa2352ca0a830305de355c14e874f1a5e121452940c58cb2199429483cf03a60f246ac8de71a7e0c0c6e182ef14b203144d54d3f851e34fa519cd9f07860f3c17186590cca07640eb84f3223614a410b8027043e12c41e48d4d060635e2279c4b107860f3c17181d7079207642798db7146635cc1818219004e10a46f28dd31bd650346ab87a11ab937ae21484fd1b2137966db81d3134a02fc6ac4d739b6e07640ea94131af2379c17880f51ae535e6a0981d903aa03fc0eb81d91b8a086401384291af1372617880ff1a8136de6db94111ab113ce25883c3079e0b8c33281d7079219640ec85290852009c10c83031b923714a098db709e635626dbc2c9059a36da6e2cde505e20bb46e24de58cca197c32c86631ace0bbc6ba4dc983b2075407f44f39a9635046a482ed0596504a260c1d703b213ca258c4b107860f3c1718dc903ae076426082cb059a352410b8de5004d37a63a784d69bcb0b340ec81d70596352488d86590cca14a46a583cf0792431c1808d4105da1d9452c44f3847a085c36e802689830f0c1e782e31b9212c426086590cca14a486384f29bbb1e5c1524dd587e61042519c1d703b228cc51a80269ba7374c27d84f71a9d374e6a984fd1b9913ce1e781d7079207640ea8301282635e40138a3713b613cc5194d7983aa28e451a89df09e703bc6b484fd1a8113061e183cf05c6372433281d703a619640ec84292236009c51b89a309e613042938a330a9602fc6a944c18982130c1528a0b1af209f41388daa9af336d41328dc089e70f0c1e782e303b2075c21480270dbe199432c84570a4e07640eb8429004e07544ed8a370792431c9fd94130f3203bc6bc44b187860f3c1718dc90cca075c32c81d91ab2370c2798027042e1b7c3738db7059209945058de51ba612c46ee8de908ae149c6ea888322224bcca0d4de9842e35641e183cf05c6199432c8de91466149c26084c3054937a60e980bf134512c688484b309620a926f2c3c3079e0b8c10b8db71ab20b240e989a30cca19642188529017e28ca6eac1d903aa1ca40328dd489e70f0c1e782e31b92370c6ac877703b20754214842b1ba6377401a872900ca13cc6db82c90e0a09948a98de910e913ce36e823d09e6379414e8d3f821a34fa6f4c0fd1bab49346ea44f384c6370c2158ddd00ca1ca42148dd3006a0f3c0e581d30792120c37c8de9116222ec21e843b22e611a4235867309e6159434a888d11a614fc07082ed060226ac0628a1e9bd3019439481d903aa22248e28dd5848a47646b94dc98cca075c32c81d90432009c21486dd0a5237546ac94171b6e08f414682911b9237943f08deb100637a2a0bc1d30592505aa0dc7971bc9375632c8665085214a42158d4d05961bfc51a8dd51a9e354401d941b1aae1c84241941d84fa4a6aa0dc6590cca10a429482cb146a37546a784f70f2e354a6eac42909fa13ec6ea8dcca8331e5c6e84dd588521e646ea4d4d8dba10ac21481d31a9a0b34a0bca35017e26926a6c1d703a6353c6a88d490dfa08f4131828d051e0a446a68d2f1aae00bc24e80590e421d1448f892321ae20fc21e80890af606440cf814f1a8550361e183cf05c635640eb81d91ab6505410c940d004e098c13e86dd047a3522a0acd5b1ab21bd41e183cf05c6075c1e481d91a960c0c17794130596352410b911b004e353c2158d5100ca120c49b541383ae076450f8a1d004d503638f86f503ae076410c8027085210ac6a78d510906) (ReplayFast.packedGroup 6 0x21c441a869901f6359c688869d01ca101c67886c90d9615149c78d0909c214fc6b082ef1d7a4634759816102a6343c3168b409acf35b4206840118260fb42058cc901ca1a4c0fd907712061a9c1de80fb1a16359c2a88d6f0ac23b126b7c68903dd35b6206840118260fb42058cc901ca1a4c0fd907712062ec43388d0b0aa21ac26b5cbb11a120f7c6b4c0bf03c5359e6888cc91a1615441878c9501a6342433686b09acb102c3c488109ac31a64409880f07da1ddc99c81fa876f0a344924365805e1be43908365011220f441d90d722ae10f43008d4486cb1c8401786f90c32183c91f843c86c70d941db83629abf1d4c3be42618e7a43943518261040d355e34a856527d2172a295c0570a55354e38982d704793536888927e9a7701349364d378992252a698c03b0e0a10f252cc069023606ac0c541cb83ae07640e54a53a456091249cc6f9093224da48ccd911b3612046ca45ad8e0a16b2427c7050076213a45ec099013606f415144f380ca13ca2d6c03b0b59213e952925081bb0374698884f1b3d22ce01d870522a521fe00d91788b5b10ec866915281bb367c49c80dc89e71ca445e44b18e0a4b0206ec07d1b3e35e406e847d05fa3674248849d1a76372c459800b1a6e354c52c41cb842e011c01340dd9b3a35e403e8d9f03a607640e5842b022612c4014802f005a00ac6e28dcd0b5a0374529909c8963044c6bc84b1123221fc6bc81cb022612c448c842b09e637140248d4c89e735e40e58113096224646cf81d703b2353488d8a531eae37846df86fb09e535368638a59820e35a2529c71125c524666cf8dcd00164602258c113039635e46cf84b1001601cc6ed8d5e8963044c258887f9b6a431c6af44b189621be443f48b39bb6367a43fd0c7020e359c45984f380ae24da258c113039610ac6bc80791b8a01140838d4d096210ac6e280470e7a01e437c8919020e22cc529871f123e248c9019111107e16042798089218e21fa258c42b1b8a011c022807914b2355c2588d5f820e35b2258c9191b3e074c28c84b101b60b040838d65253a35ba6abc1071abd294e90d88b290ff014c43f8d6c9167199432f86590cc6355a279c22709e516b66d78d7f1bc60ce415441cb9af201f46cf81cb116600a4017802d005616b42a28a530a3a3642529c1d303b2037416c8daf1afa1c4417e845b0b46136a2d6cd9f03a607646e680dd05b23d5c6d78d7d0e22116c69785ad1b7236ca459c9191b3e074c0ec8a530226035c6ed80d51ac20b0416c88b31aea3d5a6b0c4ef20c23732529cd9f1232002c0228d611b6213bc52990d720c2044c6e64d61808e011400589190582294c88888fd1b0d294e52981d703aa20f445b8089020e06446ca872108d616ec86381871abe064c6b04a5383b2075402c805700a636f45298d6a9b63074c06d4d75905e23f20e5cd791b3e199432f86590cc6041c0898db1039635d46f0908d1bb5072e39089191b3e074c0e58dcd2302036c0148049008e0b046d786fb2535072e3908059016a24640e5802f2436247c48e90d722ae11a423585350a664b6a6d8c9191b3e074c6ef8dd70a32376c6e880db0052011c6e582c11b62486c88a88fca13b0b647ab4dcd8a3214746e6508d8016431a830c6f908752436394890c9b6b1e4c6cf4d718faa17e248ccd9f04c624e48308db51bc6031448c80711ae136d6144827b1b6941864278d309ae324e414481071ae135561448d549bc7011c6f14db98fca36e26f5c7d50705379e0ba81c29bcb06ac04b4de38e260b6411e4ddb8a3246026ecc65f102d213e427803d1af135660eb81d91ab1213e0e981d91af246043b980d48e071c0c4274dd18092145c8c04dcf879e0f0c0e981d901ae036c02382de9b9312142344dc7807a026a6e2c1d703b2086403c80269b8719940e9865903b2036c06a80490a41370637a82770e8936ee33e83df0ffd36de83c84109b5b19f43ff4dab8792197c40a4da19a620a246ce4d899b3a09c46c4491984de0a246e04841908224626c2d0af025d360e0cd85bf09c935e60628d47020604346b180671a610eee01d87051af20eea6c0cd831b02120c24c8dd89b07372c6e8848d1b9d36066c08dda9ab31b7436f8026818b03146ac879f1b5114563888043098614526a1cd431b2136062408de29af3433421d4d73a51a35226adc4b3260535666cb81111a8d355e8638d749aab0a146e34d518e5a205a69cc881128534de23e909d1a6e129424e84911aa134de69c84831a6d34ee69d849d0946373269dcd3b092a34da6a9c3cf079207640ea80ff220a46ca43fc05300aa35bc43f8d609aa3373c2588dca9a9f0db41554d4b80ca24da6a4c27d25e5351602c846a9a7f1d5c8b84d33885210ac26c4d2f8e2212fc28ac51508ad32a624a90c89273197c1e4879b0f1e2052062c0c51b3d12c625a909c818b03141e183cf05c6199432c8663096234cc6978d3f1a8a010c01f85290b62352c65489391b9e353c26784b91ba235246e54ca9859a13f46548d51020635368638d5e9a97198c32c8043007e16c433285291a5e0b346a684fd195235446c18d4b213a36026a8c5811b35353602189391b9e35346a7c1111b99353684e8dcb2832352637f827d0e4212346a44d4b8cca196421884810a5232826a4d28b044935166998d309a7f0f0c1e782e3018a)))) (q (q (ReplayFast.packedGroup 6 0x10c43dc93f50b6e16d465c85630bf61a540ac85cca5db4ba418d923187b2324c65683ef24624bb2a33c31b28c5519683d8d6ca8c70f646498cb707de42d46b6532987e64ca2a2ec0711249511640491aaa88701c48f6544183de41a40229192a46341ec430937f1ad22e5a8d5c31d063630f2404c80928821dcc68c86790ee634643af8d1f0a9646ac3cf879124623074a2b80e71d8946ae3b98d191a3e152c270875f2886037c60e945728b2334c89c886d1192140c8d5874f28bd46ae2708c1d01ce1a642a5913910e220d429f847d062631941158ebb23563b22a21c7731a32347c2a584e10eee1e2466980e92886307489c86992671510e3c287890ebe03743b8876b07ce5142a20c809076e334c1f38d1f01d25174a208c1d01f644e434c8871106a51841cf874f075a08ac67d87a516960b7ca218153078e3acc17781891d7a1a84a22546199a6517e1898c64a8bb0edc6698d1f01d20e143bb9441183a03ec89c869910e221bc41a885928860c4c632839f0e9e0eb467d87ab1696200c0a98ec51d923b3c08987df034d510e2a2855b0a7e138468c5441876e510a8cac22b05492026a208808a297452c8ca90b0a8930fbc6635441a8925102a29c42b28a551063af83d9070a48c4a2b9459288148c63af80dd07ce1a9420680df040e420440b879f0f3611ec9189437015e02a4a2dc3d1065a0b72918c3712136431419392310e761f5c2f184daa8b3102c874545781f6102c15990a126b645f2a24c75f01ba1dc43b583e70f221e243c29448a8ab02a48585453a6e601cc3e690e4a8935124a28c6a5081a4204a1b90bb004202bc378944f864e0f42223c4470f8a1c6aa26c6db28971b5c3eb491392260d3aa24c0fb18563b42a19c92b10f137666268c7522722f8a404c3b7101250cc6ec544787a242ec15b86f0a82b0f9ca0a4dd9876e0e143d2855b1bb1511603a8916985730ac67480e71809510e1f386a528631034a18543598e235a45c25431a10250dc05780a905c5202e11c82e090130edc1ec83852862202c4049435288350a41cf83ad062a5102615c0e501d230aaa20cce9180a2ccc66383f3287f1a646db913aa86b0edca1a943d875a50a2a1dc2b501f150d61f383b7286a08ac16f9439856a50de103908100de03e2a1ac1d507ce0ec419183d1056a081c840817d01f150c61db943128671d3ca1454318f56156c1db83851bb350a41cf822b05c202d418a83d9198e338c1f7867908222284430907b1ad635b43fe8ba719da1ee40a592e4876f0f9c2058789056643149ad82df065a0edc6ec909aa85f1384074854b0d2a14faa16c0670d9d50ae00e818aa8530c7418a8c4ca84f019c10254258f8e3f3a91ac4dd246a134aa11c06b04b1428615983e701ba428416e542188821482a0fc8810445506e05782bea833039c34c81faa82f110431a85b4a82b0b7ca09c32d07a15046352840d102d503e0a581f0a81b0f9c34480d303e20ce4170540b8f9e1bc2153c74f054d04e63438138a80f092404a82a8a7ff03049bec54b26f94fa615b92d2a7b30fbc85a53cda116049c3dc85b4a7771e249dd53b98c6a4ee29ddc74f0f494e8e34b81faa72f0fcc0fd538390c235a29c0c3eb01a60b8a9a8c0e121014d3e072934b82a607d29a1c78b25a54ca607381faa61710141e852f3845635d41a352e987d2433a973c1610d2e07e2972c3e7045635d41a752e38cc2148296dc3e70296034c0f852d5828a16d2964c23305554b0633e902ea54b1e0c3d152a386464712489c3cb05c91ef63de8912a5430fa4834529d812a4a6e11582aaa5230f9c11c82b305bd4a3619e90688f071e0c3c386f086cb120c1b24dc18e46370293fc3d927fd49b634893d8a4a310b49dd524d8cd64e0a456c4991159492e01d92a0a2cb1c849644d87892a4592130c68f1b0d01e603c82609b9301646e4523f880e4e8a915c56d279947ce34b940aa3b30fa49a851c587ce4d3a8dbc037044146ae13e92e6a2f300e4951436982420da25a6c61b1699211602e924c8ad7109c4224321884e15aa0e8c2150641029e0e880a68563084c1584ddf87b6377a6b5c3df1ad545ce01d92d4a2e30194985513580ce431a2fbc49b0bed445601c9250a20b06b49cb50fd87ba4e02867c6872651433613891c4a19310ac8d5500787fe44f249fc5370e4a0bc449f5005a00e1f643f087df200923e60e988f891ef075447b50af87ca07b269dc7151a7537162158dc4a13b013c948508d8992492a6f0c3ff27c9377e33d94069bb71a7c31986c89baf444c17e82dc827341a40f780a9027105260a481f09ba30f7c33e886120f607849a5908a9b9b19d409583df03c1372e12491a083bb14842928661016a16dc09381dc831b1a740c64dbf8d0215743624d698cf635a2099c3eb026536f603383049b6b36d43788327213536e6159840b0f12426c1928d6e9b6b09343c390c49b6708ac09f83ad05460d1c3cd8d749b63206c89a4daf8d1e19c43574d8587d207b2052c0a5006236126cfc69702aa07e26cec69f103e1b2a6c3c5fd214d35fe20190ce9afb05b420283789aeb0f2c1df822b05bd35be181830701524d0a6b6c3d9265935ae33e81e29acf1034200840b1992304c6b38d111a1644e443688611ada19a434186811ad535b62008d671a222064200840d1826102c6648d0b2272) (ReplayFast.packedGroup 6 0x1ee43fe4361a10202a4a1b42f3881a1a940ea944907b20f9ca299081040e5114a28806f07a2504448b831f0f920bca172c75d05ca195c97142f38822227c44882071efa362c7b08151112e0d841798cc6a8a31e143c083e7081a1a940ea9081286e514405483e724631dc411c82e49bb351ac918946901f630ac19183e728ee3afc1ca929d170a3764a42cdd110d951de1f384070646074c09f91d907a20d1c115823905a207c434387c70dc61f3c1bd837d00ea0972a34c6a52109511684080af286d50e63e3834aa65303e41025231a46230ac07d8ebf062a525a918d46b0d4a0754203832307ce50e41e85093826e051c0134d07a52251123b7c76f065e424c918946919670c6c6594c119822341c34c9328a8df1f1c1a65329982251bc0fd4cb3a8da0f646498cb317ea0e2c34c841120f24ca2a25c65303e14bb60ea83e9250a04fc974939f21024f94a4c9193008e0d1c1a68327289646f2918c7892822102c18d92ed294646ac649874f012a52141c582a92462518c39d84ef29061ebca3b54a38566431439d9479253b1d3c94e52ed8636075494293e529324bb46495499a18a426ca1fc73b064e1f5a849d09328d20c6ca1f546987b251a418e9434a87f51b41ec8c931966519c591943f17e950d63c482b328b24d6c8be92b521621d7c3b98c71286a31d45c28bc910ca02fc466937ca8d30fa40e9878908160acc84d945926b645f4a4c81e8a1270c6c84952ed87164bb2a29c39707162cfaa03c39507163162490c9210e89424e1ec83691926519c8d583ef082222844309093172e48c46b5855b02223dd2849cc9307de1e241ec94670822228483d946328221f2435281d507d21a1c0a581f1016a501c9dd875f21261ffc33c8caca80f519c2a2855b28d10da63c4941101be1a940ea840b07ce0acc84d9459218a42ec9ad8327064a1cec97c874f1aea1e7c3b5877128a60da4103476f865e1dba875c3f3072e36dc6cf476fa9420f643b7831b21d54dee3a79406a1d72fd465983f301ce43ac0fd9077113e10448d583970e9e0924154809516451dbe18d876e996f1104292476f8f1250443e787d50fa61f2435294a1197232dca3b8cad0ede1d2c2ad87a4996f0c8c1ec94a312a6255c41988371ad22e5c65b9085164532de1cb860f26f61fbc65b87b92335528e33c84ef06460f646b687fd196e1ee48cd8b9701b602fca518d7d0c6a051412494a5869a42742da54a396460e5c734519b87d2466aa50c3230f12102c159909b28b24d6c863532997ea4ca4659549f872a0e5c58953ff8cf21d949ff5477881629145248cad28ee500ca469342a93b0fc41f98c04a9374fe4103549987ce0f2c19982dca92f0e5c5995495a31a245c0388204a92708ac15182ab011e245aa48c91700e2495aa47c159034948d62219234a91b0f2c1e083cf24dd522e1e583c1069152260788026a90b08cc04a82aaa15b081c856818aa8fb0d241a5947b809608f2a3bca4514921bc242dc85b1149519e649838916452f2633c867d1791511615983e7218a0c1c95a82df043202a40388dcf045608dc94b909b0dca4e161928026a5c70ccc0f8528d87ce426c85d83270de121fe33c86751a590da643f86f1031610a42f184d2865f20241b4832ea19f21b4430907b25824cb45dd92e91a450cbe19785029b7b1a1422092e30b5d140e64f830f19a50cbe3c4840b193e0f7455085030ebe037494687690ede156c9c2879b276e2eec1f48689250a433c834832f00d636f29dbc3dd0cfa4b0486187fea70b1e242ad8a9d15424edc06f8d650f52347c34686a1183a502c3a7874701ce349467d83b1221e0584a4181f71a4621b43e0867520f62002946c5030ebe327c68c867901824dfc4aa88cd26fa347a332c7c12709140e3c48c9f07ba2a7455085031a32156c33293bb0f4a1d2c3a3928d177619f4960886912b21ff499687b91a461a1422094830a421ad41d886610de20c8ca0587b6a51b2a84344928507d2102c1d8832328ee49bc897865b251a1eda281c3dd0cf21d9406087ff12aa233428193bb223b0c6463245038a8a140c2708d1e86d320241b49444a19f074c1f48689219e07bc288851d09ae13742ea863c86d30da4a354b738d1207c21b4d47b06d21d3c8d543698ab61e24205875f070a51f48d5839f075a2dcc3528369225d2dce1ec946d0822227c450907720f61ffc322867d16e62eba1b4c7c9075a0e7c3af83d9070a5204103847b28ce110426b84d305260a642fd862706060da488e94850782521e3dc834ea90b25043fd5483828a505aa05c7d3281551f68d5839f28f90cbe1f490bb065e051c09b83d10572009aa40c24b01e60c12a3fc68907d223e483488f7234e4fd609b8026a1271a241f483d91646324c659946307de11040a5841127ea07c444f8cb90a22239c34a81590c1e424aa3ec3e9070a433ca33547b870a46ac1cf92eca8f30c0ca218306a8ef0fa40e9832328e9370e27384e9057d199632c86651b86149aa3ac40b0fa61f3c937547380921372a38c13f069d49be85d926f07a12dce578913b16e551be68380e7182151b61f983ef18215116404944528d70c5418d8c84a12f425c103544987e25122a22c809070a51141cf93bb0ab64bb69769466a8d30f645918c93195a32cc1f7867909c2104444f88a111ce232483d84ff0ffa)) (q (ReplayFast.packedGroup 6 0x10421c3c38718da027ca4cc0831c252bc61ec82b307ce2bc4589867d045642c416f9487816a1d7c6ec4cc7862a0ab4a1494491666331c1c483d904562e9c1f384111142218483d94a7167e1dcc6ba536387623e0259fd0992116049ca4343938d0a4d8a1c3c38707260e2462c4387967e0e1c5894b4f810202145a754918d4a1034a485495864a046c1a3549387b21ff2a44c22b079635d485887730f36460c01e82a4a90b1f5440b52d382de070a3b4c76925a551fe0a2834c9bcf08ac170478d8742379a3c5c78d0f164a32a3bc77305c151d68b58d68a8c708c41a3545784620d32a25c40b0f1a0c0ca1ec73b282150d6352935d292a5042a0dc781283550261248d7ca7ab0f5c6b451d98eee1f24a084b73881a1a94a5642ad855a0eb45b991aaa11f06d41034b73855a0eb45b98cb38f120edc65994590ebe515a659c40905661e249ad9411124a43125b9d43d05591dbe1f9941886a305cc23885f4855b0d445b982ad0ede32cc847840306460fa40e9878907a20ae48ec8dcb279605c407b51d9864647641f4813f068e1c5ca258013047932ce1568b7306a21dbc659908f827e0fa42049285273e423c97493e50ca642048e0863903910d4615693d506a20c8c1248dcb1afa05c43c482490806501e9e5830314930ae407b4351855a4f545b9831b172e32cc64983ef148a29243c4840b07b252041c594630822228483d908b0f720d44092836927e6009a092c145064a04929eacb7323554da610e9384a6a30acc20587891aca51e439d90c4a5db1e2406f51ad87ce10249cf908f018e033432988f71e8a009a6ecc7ff218635aa683d07b10c219f46b587ff016a1d7c95a4c718ca64da25b9c2ad1bb20f9c09f82b103a60f6420587892942341c85d875f0ed61dc48d6946d063a2dcc4ac88a70822501c6da838b14fd2dce3ff8b730cf231c28d6c78908161a9497694109bb30ab41ec831d294250d43c4840b03aa50449f2949899d319a484842e7856e0f420b5c16b05cd30ae033809a96e70f9c11591ac8563034c5b942ada8d60ab43c2876f07ce0ac4191923f295e11cc61580fb1d860c5466d8ce908be33ba158d449056237641564c0587ce0f441a3823722f50ab6a3582ad064648fc9a89477185630129bdc7b923893016a4e83e706460c546028ba719de1a5ca4281faa6a30f9c19194ae855b0ab4a3545d3a632117c32785d2975f2ebc649412582ca049298cc54f08be14ea156d449055a0ac618a8cc7180a30ac1ec838b0822227c450907720f607ec6b682b119d946b61a3834d1aea1ee43af87faa23b08ac1514db38392070c034809a8563228483d86450d2e1ffc3fe8cef05621ee43aac6290ada46b2156c3e728920f64352840d2822037ca4a83152852331c1158db307160a8c5d384110f36447415682de8563228483d886107ce0b045d3908b1ad635a488e87bf016e1d54158892f0ecd4476450889f039a374418f8896a19f0fe40fd4f4583ae0c9484d4edf8cfa0f7c86381e086d303cca4441fd846e050c1a641f58ede0cbc0fe8b4b06d2327c0fa8edf183a347c19183dd01ce1a64867840703ee47cc0a88d250faa0df276fcc9f0a061a943c4912f0f9e1f4c54e8aa11a3e4edc68c937b223907d63b7832f03fa0da464f8edf26321e2467d8c1d07ee2d2c0a98d1f01ce50240fa886d10c2232496093ff177634641f486890ab607bc8be807300de3cf479f852f1e894c6660e8cd301ca03eca044edf8d4a10349a88edea1eb1f0430c93189dbf327c35285030f12347c9db8d190ab633ec5a5839103aa2a745508edf28fe43d29dbd37f113a4ffa9bdc55b28064eea87acc9f177602f49db8e690596468c0238f509dc7051c9ea4edf881a1a941058d1f282211ec1c88ee31dbe14bc76e436986d252846698d8d183a039407d832307ce2d2c75f839918ca1d3c11591c51d920d1c3f587e11d8e3b3c3ea882c9b1b0c8c20383e703aa0f4435294a128890da65a58cfb26f6102c159935b07220da460e81531b1a3ce487a909aa6f72d2c669937b183a0394a0494750e9e08ac8a582a300d60aaaa3accd319f631949d3838d294550265a58cfb07223afa9bdd461081a1a943a7949283fb1dbc19781fd2812140c9bd94aaa8970c8c0e983e9027e47641a3871728ea08f48978047289550263b781fd065e33ec64f8d1f061e334ca548c1d01ce1a641fb81fb10da218446492c127fe2eec68c83e9027e1a240f894ab0ab61d3c04a93bb0552147426e84d70c5e5022a55d11d193d52a63c4840b0d4a50449768bbb25824edc434876512b23464995908b2952348a0fec76f065e4a7463281fd294252aa9d1c0e507f24e8aa57c40703aa35f40b683d1040a0ad403880f883fb1dbc19781fca94709047b050c7a186422a0fecd1f19f64a74632838f2962307407394af08161e2415994a328b24d6c89790c70d42426c692831f03f952be67d8c1d1a3e039c632838f295d52c6352840d29621e24a51912ea9634a74a3054ab8626334a3b7c32f0ede52ac1794c11a0ee3042a57c0fb1d7d52aea55946aa95b0d849cf4bafa5822ebaa55d29d285152a63dc94829a072ebc6b48d02a94f2e9c6b48ce2a8a308dc8c152e381be376620686a5288a5142179c76f065e37641798c2b01f6514c75f4d8b819a009a179c76f065e3764179946a922f) (q (ReplayFast.packedGroup 6 0x4d92125c2510f120944159830704ae0bcc67d880904962a7455081f514fa34446329479010a1d0c85b8731071e389a125ca9d1542075462c909b049629fc1db8bba901309443c490c48f17506468f425784ae2024408821904a20acc1f38c050f161b9439b8f451ade0b7419c81e88f17202412882b304ae074c1ce83a9102247b4a3c801b0f15095e6838809102209441f38b850e6e095c8c5917d21721d7c8504b8587ce0944683880908320e741d48811056647b4a3c801b00d62e143c587951b41341e128881110120ea462c4a7d85660f9c11582df0ebe037453e4c759aaa34f41438d3498b30754159944b05ee4be4a218075040920461f3881108312f8e2418e32902320241ce83a9102209441598301218a1e443ca92b522fa006c3c581d31b122e165f18c59170a31d41fb83df2832341c436541587be341a408c80904a2075486283e708320acc3c8941490134304128436f86460de2128c2f304a20e14404881119a60dbc60e83f928be51821b7c25110120dbc9d3c39f29210dbe1b7943506da4e9ca08481187520e741b7935d10362042404c251070a0bcc99f8cd3101230741fc92e328bf0eb41cf8b4b19f6054c9a7886f065e216468880830c42069aa2ac86f0106509e3108859034d4b8e179933f28c12026179933f19a60c4c179933f18ca4b8c3528d8d1011215e034942690130bcc99f8251075a2d2c4048d110c42020c352838510ad29fe1e5832514fd215e6888b4b040e42040a881a710ae218483d945520da4ba46028d1908aa348c04c84331c29515611583e71776522459fc3df167d37661ef867d1bb150ee05a94a2a32f256440050f785a60f426c6c20700de4202602c3e7028e03340f44b5f812e498401f81e896af1f1c1a443b784560f9c1ef8b57076e47125abc67d07be0f2c6ba9487216120b6a4a80690309094617983e708262a8454e8cd316be517c11590f70646093c12891c5068e2d5c1558709105a30748a580e51bf2358c08682e707a2392c37880450f5e45ec08d837c905b0c8c8e2822b07ce0d1c179841315424fbc6028d25105a2d2c3078e1b0106529a5abc2f328be08ac1f390f706460d1c5af824f0826334c5508b571b1a30748a580e51ac60f448bd813503ea0262602c1d50646301287bd45f04562d7c1f3841319a643848cb82ab0e6243dc0388075040630740728df91d8604340898e4b1d8a4b7c3a78ec1090a34428cbc3e7082633eca2f822b16be334c54e8aa100d652c45a59197183a452c07281531d6652540c25197a8aa080c8cb943b216151565ab822b07ce5254a4b86a328aa42025abc22b07ce00fc01e8b56a8ab4fe48bd9454a9632d7c035887f28be0a5c87083e7082633ec66980951a22524460e914b01ca3b0c7678ec91d7e0d5c2468eb303663b1aa2fc3e7082651825afc3e70826334c54e8aa128be08ac15082a316be33ec191837b06f247141a3872d292a01a43d78709007e009c37881d905cd2d7e1f3841319a6517c11582a305422d7c5a583911ec20bb41778ebf1efa1e3c3a780671bce50b601e809896bf0f9c2098cd328be08ac15182a11542024404580951a2250b460e914b01ca3af475f82ef06aa3b34759878f292a2d7aa16ccd327ca34941618d1f01d2153c22f8ec31f2a1e74a16545f87ce104ca2f52db8d0e4b6aa57c73b00e209729d3d0bd04094dbe1ef909910d24dba7a7c0670136003407a4273a74e09fc1398f4ea74f38441338e0e9ed73dac13a82731c393dae7b5828b1c210cce19983d09bfb319467d9423274e0e3c6fe94a9810a529e0fa8d10a94720dc6b554a187ce08dc0a38346a93b01c403a8eb2980b04d4602549981063442a4bc069031551261c88b4aa85300f416e536585ee3d140ec80dd1af2009c3af80d11b9d30161f383d1180a050c8bd52918e620c0a6dcd35d275e20426c5c00f03152f2612a8302966701ac8f6478b870e1e2a53fd0b1018e362a53ec3870ed636d243fc06b231d0bce20782f28ff705f49b243878ee24a42179c2ad16662f246639453070e0acc85880cd01a60f9c11582df03a60bcc6eb887f07de0f6485a87fa90ff29fc53e8db88ff70f9c16f875f10fe1fec343814b0f7216dc2da856d0c812f26156831d16262f24599487f85ba0b7c069875f10fe1ffaa07c0cd05b9429e2048789289651e2696c603214d340e0a8820a99db06041be4cdb9262249a5afd17b05bd2d5e85883cb068d2cce15682f328520e1c5ab839f07ce08ac1918347024e0f645af895310b20c545998cdb292e338e041862103512d7e1cf83e704560c8c1a3814b238a1ee43fe87fb0cf219d43af8d2d01a6379a5abc2ad05e60ab4a29944928520f641c384111142228c83d885916ae0c5466d80830c4235b40d48ced024e1a1c96d8d030cf2338a5abc3d91ada2d7c34392db02962d5c33c8d038ffe1ff43af87b925c931b6343940e974f19e427d87fe84b34ebc870825900ea17d2578c081010631b21c3c2ad063a0e1c5d38af1198e2f261798bc8998f100c15983e704560e7c12482df218a1e3c1514bc998da027c659839729312e9e191831507ce50a45d3822b073e0f641a483b7868e1ee409390c721310e1e156831d198e2bc41798bc905660c741f382df076e08ac1c34bc987b21d7c3b98bc90ffe255c4ac8837114e340c1c4c3ef0712) (ReplayFast.packedGroup 6 0x4c3625c80989c7f3bfc0838e3ea5ff3b440838e20a5cf007400780d6a3f302bc171519f8c5216ca8c8d0c3076d462e10b821905454546270854b0a7d43de01e80d6a1e71e2418150dd8e9e1eaa84bc0e723e5421e2039484a0e30fec1d184149aa310146a84d7f9afe0f2c6e54f4fa1ee218a6d0c3291b950be617c941a9b1703846bf4d238c9e172268fc16d23f1346640d92ec99f71c341704cb78ebe1492652c55b196d327e226871a99271cc4a214c4d87de104260ec3f725cd30463e08d3c97eb0ff420a4bbb8cfa0f7c6268d6a96bf12e42f84a9d953a3de25a5c42f085216ba591c047008a0d1a578c0db1cf929f60fa8d8b01b1228e1d694088f170d2c02583488a0700fc150424b860e0c0c038917c83eb005400580d882fb102420c402584960c6c2818789004a10245d7817d0f16518c352820703ea504490c87c924b203c4976824b07ba0e1455090dd14fa2d2c9fc856d0bc6216e227814d21cd1e2e5d7878a849705f428180250812092c156c6a50f12425a125c24b175e327c1568b2307b205f41c28503004a102464983ef0d4a07d410384111b4232940a894271145080e20482028a031a1429486610b6d05f62818501064600940be93ef20e2102412586a50f1607d41038641274a216c18d8a7d8c82347c69292ff1a22227622f8f9690b7327c591908719711406012850308121a9410388f720e2092c3c481f528221e2c28094971e9e384c9a7803d0082003c7348f5103160b242f18ca50c423dda3c5c0250a061e24a0887c903ea4bb420486a5040e054412593e5055a349464f8d1f21ba344434a92850c16117c5dd85d1258221a4478450198224c32197c3e90a01080e5af80f300d2080a0b8d45500820d1a012c78b065e092c012839f292900963c58503065e100c19181710f1207d442d82491b960dec181946328c21f541e082bb030e467c01290bf2815216e04f8a7d15e105c63c58503065e100c191878910b6372c0b8940690b7092ca4a478ba5860cba280c13f21e64e7a197cbaf049633ec3c592e9175e22741c2824b0a020cbc42d831b183a190ca4b831b1e9e054c69186191c3634647a04501975e14023c5cbaf049633ec44e8baf0f160e14125832f2316216e64f8b2317ea32946d083d928da054c310841110b6069a3c5c2ad0f1630725d7c3e12321227644e9071049607d45d78cfb99260c6c67d4baf975e4ba412591510c8630447bb9497063618846884c11a8a651225d7c24b293e2ebc67d885f28da3042a4fc24b22a2462e8c5831b1839462e18d878b8f162eea578caf11c2545468c58b2317ea36840a98e131e7234668dc9150913b41c4280c2ad03ea3074688824b055a327c3c58bbb25d24a149cf8d231a3202d43b285530866140444e937e8f1733ec125878b193d41c6281840b20e14c36a298cfa8f171e2c9604b4ba61a2d2aa4ec2b9019202caa4cc70d0e120d326d0cda116453d3e7a7949706363682a4bcb4b06362c8aa4ad1ab2955522637486e10fad521e313856d26ef1104873417d82fa4dda86ecd1f276e4372a35c23b0699519e03a8304a8c7086c10c8302a80f0924a03546184a64ddc0378304a8bf1a8440b545787d231b40a590f2a7f703dc9fd5455868e42fc11e5435849a0c12a14c56d0c4e1a1422085aea81f05f40bb8026a8130c8ca0453f587ee50629b2c045008e0d327b5c30706021cdc8f645038496140c7b54c3d8d0a44625a7c40d06c12c4e00580f895e32d3c5788b128a0730f41d485029a070384681534f90ae0262771c68907d23b8a986d0f51a454c2e430902ea5ff2d2c3078d24a5c715d4333519787d2051ca31518ba8ce327a87bc859034923e61f481d30d1223e48d390f6a2970d2c85f87b10f8d43de9fa92a0a1e742fc97f8346a18f253499650bf868e1c5c1a547fb880a1fea859c32323354286191930a8a0751ac281509b86921c4ca3e509987ba4cb27f4c14328ad3dae7b5824b28d53dae12591fb0a053d3ea4c8b4a9c4f42548454ced864633b2708c7d7282137f634285209b43020c6524d8982564dba6aac399034d35463518181041534f686392c0990b0ffc85f4c4d90d2465a3b4c7810ed10bce7b582f31c2530f6626830f062630f2626cc4d0632321269ac6a52155341e3958d5099a742cc2084cb3808a461a3c5c3f70f1506a698681a8970b19dc5c24c65a51e4984035838298b319dc1eb8b858256078254ec26b1ec129fe0b8937694fb527c6328399169520b61f3832d21ed20461f38237281d20261f382372851094605f81de8497092c20582508f17217c83b878a876f0f7c6b442f3851209bc7f4425184960fb41798401081a101c6698c1d19f609441c2832f1a224b8c1d68b4b269e054ca2a425185e6092c2008cd3081a3074072840719f60f141f382511bfa08ac8e283470f720edc5a58153293a43cc07d8eb284a30bcc125840119a6103460e80e5080e33ec1e283e7101208ac8e283470f720edc5a5815304560f9c1508251105a3aca1dbc2f3049610041e383e7028a04fc1db8d23177621a433a83df12b220043af82de90130bcc125840119a6101c67d8c65048252a42068c1d01ca07d47088f4f1d790ede093813f1776095e1ef909884a3019c8a5424b85e6094412b8aa1153a092c53e8cb2849720241798257153a2a84128824b04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3132abdc12b04ae235cabd50418d3e0ffc103494f8e0a253a43bc2cb04f621da2dcc069007e16e2818d0412b0238e280fd01f206240642499038ab03406424d9038a0834104723848520514106240848f1c61407e80f902908fe410280fc45d090e407aabfc067013145de3949176aafb0a746f1485590aa24fa80fd01f090240c2134cf511ec209a4709557b8bfa36baabcc67f0b5d195e33086570b5d5576aae8dc6aaef1a142d7494f929e10faabac65b0d9155ce30f86b2a92f0ffca4b557182a60fdca81507f8cfe189483f491387ce08ac489556f8cfa1aac869908aaadb2414430907b1ad636ec65bc0b5196d4d1619183a1268925064a0949289e318443e086790aca1a3c9c38903120a237c83d85870ffa1fe41da84f1113155ae20486a524b2081c0b28368928b104432486b291df23bc4a255698e5e11caab3c0ef26714ee634786070d5d347e1d28d1e84a319ec12853438d0e4ee21b2c05906c9361e1388d86a34f074c8d34da1874e36827f4c3ad1fd10aee15d93429bb719fc6ed43cf879e03743af83c305c50576032815ca4ab01bc92a4d6fa8c635ba62bc15118ad058e2108162a74b01dc9d24cd387ae334aa61c61f29853fc67f88ed905de3c12ab2c3dd0ff9558e3088b6e99a7334c0f152b3826a4acaab0c7c11399116e38a845aa99f0394a6750c3a1864dfaaafc3f31b3d41d66e88d6b079641d2867c0e5219d557600a800b01a95416a8286b0aab71a4c42f886120ee24140fd810b0d61043e0878df9021a392aaaac5b30b621f1402484569c075554701810d1ca5556687c85eeaa3354646fc81131d890af615e875caaaf550caa2ce2d2a8a3902a97d52f0b6d555608181071be9554e33086570b65554608f814eaa8f085caa3545187ce0b7ca2882e289b718d426d545587960c8ca3c4325801e0c9409d945498db0fa4636554f89fa2a92929c57124a545fe193917ea1430754850554da12641a2aa5cdd1120955261eb81e2aa87550c81084852065551e10d82deaa8b120c71a55438922127480a54eb8cda19ac68a54d1a9a20c74a755365a6ca464a959c5752565550618a8c7caa7b54f45c5953f862a2e1aa9ec31b061e2e6aa9dc61b173954e60ba836ea3971c3c8e58774aa6f1c243868348aa6b54d45a386091a4154d630985fd16912f16338866d0cd62f12a99c31b14294da61f4936906960d2410b9092aa630f646ea5449875a0514a24550f842e543aa97d113069954b605f8b62aa571a4c41c81f6aa53115c00886f0aa4f5494526830f1449549618d83151439548e1919521880e0de2929c32524a5547e389835aa5670c9495953cf8d264f3c0fb551d84e23102a8ad1132a29546e59180d6aa33041c0858e18aa2f1f141a4517f8f8645faa8ac5b1068a16ba992c59d2649544ea89831d06263322a89cc43062a316aa58d411081a4864103544787ce511aa54d4b1295154466b68cdeaa1f0864150550da05a40f42488e3aa6630f9c998550b9f621c847cb55098e22114aa7fc3c5077a0d3aa66c03f069d501e1c2841097ab53341ca838b17a911b620387cf280d043e08381031bdd041623688550ef504060878105020239ba084c61f29fd04060808e18820b04140848deeaa0f01b4020809aaa0b21ac0fc410f9d8a392c0878df8aa071a4c9e781f8aa03030405e8b6aa9ff181c3088b5ca9fb01046155413866a504a932c32324c953eea2690d8a9f3321c9f08ba89fab070419c81c6960f2c1c1c58b089c4753e4711826b05063892711ce2304ee3f52a7ccfe31c8209a47f654f78bc6081aa72d4d729c953d6a7a8e6f021a3862a7ac111022637baa79c3cb07820d3aa78c6070c223482371c4790dc615e2a77c16f0c5e17c2a76c70d248d53ae18d8bd0a9d30c3c66854e3a97a538aa73c33b0b694e161f481d321764e141e844a98e8612a288ec3ad223953965f4830f17f1538ea718313061e30caa71cc79063231027f8c2f105da3fc2a70c6e30dae1f1a5abc217043a2d5aa6fc61f0c222c02a6ed4dd062a0c745e954dd97f20c4c5eb4b578dde1b7c5ab54db9ada0f6485a54d9a0f64dfaa6bc31b062a2f92a6ac69307e6534e358886b03f553465eb831917d1531630f94c4a99f0fe426054cd97ae0e3c60354cb861e2fa2a64c38b17cd0fd630d86111a190d7e1fa835ea98f155468b54c58c222d1aa61c60716414f4634983f327a150e61a587af217f42fca1c54c1862a0c7458254bf919e1acaa5ec31b062a0c7461754bb8c3e1fcaa5cc315296f0c6c58a54b58d1e1722a59c3dd18f150ae00a942aa9630f7461954a9a65a3182a0dd16b183936b61ef886120f635ac6d680b528354e562009394a4571a1c91554a7a24a0dca43bc08910ee454a09ec0cd027a07a2589c00d1625528e0d88206a93f003400580f6a2bf42ac8af549b875a08c404882a092371a2409e891a9b43059c6d0539587524e52a4bc6a329350ac61f582b082931a1c1f580cd029144068809150a92b1a8c8e3491b819e07aa108c2111236090aa47c3d90ffd52160fa942ca8eb0f9493353818ee64e02a36c4cd2401467e2b6919ea8a751d4a0c53fb803e00649fd54498c6a418a117c22f05c103d600f801901e9005e00e801701f1222e445892ea84f1a14333850f0b6d506e3af82e0a813183ca4751c98faa4722a03c32b06f5) (ReplayFast.packedGroup 6 0x10bc34686930d221aa45dd94010bde05443e4874f0faa251ca7781b113b2428c4f4494780fa262c4a383990722284a4a3c1a710ba251c3f94bbb8d221a3c5684ad78c0e2b5a556c67d0d5e2eec3088aac9ba70f7c430907b174e35aa5ddc5451776366e2a88555156d2ace430907b279a095a556c5511595260e2a889fe8a5b374c55989830cfa366c556852d28e62414ab686b10a8a2eec552854915512ac627c84f71bb114b64c1842b08523e1c7cb852d120a218483d8ab11ad636ec342954e8a5b374c559867d0d661abc2968aa89b37374c55989830cfa076c214857b1d323e1c6cd8e9f120a1acc35785450d1a565434590aa9d3f218483d82570b0a422a74ccdd30c222aca6e9c9831aba2ab43e089831aba2ab436e86ed0852422c4ab883704ae1f1c9078fb69abb10a4217867f1aba16c46d7c7b9024e3b7a6aec429085e55e24c1c3df03b6004c21480210bf64fc4552898301ae02fc6b4886110d224144ac8daf1b762acc6ae86c30d7e1ae46e990aa9abb10a474c8d5d09ee565c74f53838d3a42aa558c429085e218483d82572116049c3dc85b6930717ec9f88aa52b220f7c33e8ab113062acc357938312095646acd8ab113065642acdc6951551260e31686251306362455655998d8636a4acb53f1a7e25654acc89f503aa565cac855998d322aa2acac5230d025646559956d8d222aa29f8c67d2ada15149f895952b2e2acc357956f2b2224143428861155a161412b55978d6e1af485555958a8a1964ac88ab30d8636a2ac8c67d085210bc357956f120a1ee44308257024e16142db8aaca7e34fc4ab6c67d0852148c3408ab32ada1aba9f8d3f115661b0c6fe53f18a8a10a4359956f120a1ee4430907b04ae35ac6dd8127016a1d7c28087c11559148e216842927e2148c3af9575816a37622bfc57f0b023b7a6fec4291f252eee2168429085e1a142d78dfd0a461ee43af80b5177551ce83d88610852422c12b87b9024e160c2da8aac894310ac21484a1091e404a9afc585087d4bee01e94728877127437c843a90ef1bfc43b436786d60d9a2f5c06b0bd54bae02a92eaa49f03f48ab924f048d4bae016819904fe022274bc6ff1d2d09ee7ac827b1c354af6341917d25171a7c36451539c36041c7634f3d87ca04e21ddc4f90775296637e8a588b83454c7d88fa509123e5a2dec5bd1e7a17047d045bd8b7e16f47a34f1fa41e3c4c2bf8f1ea41f160c2c08f8ea3c716c49af85b2a2bb1bfc85a5153a2a63e9c2468f94a2a7127c2438f98a29719fc36351358df609f48b250b5859609e48a94dc5809e371497d4ead8b764952754c3df216a36ea741c1bd013937960348de484ef09dc02b8a528a63017c29891da94b300d474148eb86a616ec52c443b923e247449190d722ae20fc390802f23c63aa46a28dc90876159434a84e10ce623aa755c0590056067c0444ea980aa06647314e9d8df212748f14b37a2ba2cdc1c58b408bbb17748bb4e8ba41e478a744c72300ae247449180fd22ae20fc8f0846b02b2398a741c4fd0875398e24e92ea904b17844124e5f89764af2108c2ef0ea60842279c2ef09e539363948265108a22044594ca18aba1e643cb80db19423aaa6fbc06b0526026a650cca10aba036c3cc8e4d1bed395e138806514a539362ae80db0f2e1e4c3cc855f23de3a0c72b8ead01b63a240338e4d226a1bd474e8e8b1d321c84032827114a61d14174891f123a03e407d90d722ae003434f80991cbe3aa435e914a9cbf45e48e68e5f0356398a8a5c06724021c84032874514a62474174927b01f600340588c2b013222f496382990c66081c1e283bd22953a260338e4d1d113a0616591529c9b444c021845708aa4a4c72680990e2a19fc15181b72aea16ca72bce830abe47bc2ae80db0f261e647408e569d133a742418e989d0347bc74e8483091a39ac021845708aa1b6433f8d5d1d521adc72685910cce00542764e578aba036c740827d0df63a2439195890e8a395c48f82cb1d2f44441114e898df609f47448e8505961c8494582229d0315742af95911d12395c740958922261be474b55918dea56447428e512b130174ac455919cb21bd402f8e8b2b1309c41768a529d07157c8f7855d01b61e4c3cc958f2b123a74741872101b609f437d8745123e444411182cb1d595626ac4848d1d39562674e84832b123aa273fc2cb1cfd563e0358041051e026aac4d58900863a62ac4c06b013218cc22a8e989c9b010c04c863308a93286726855d01b61e5c3c987990abe15143bb958900b2563cac882890e42041c73a8e670dea3704529891d061e455c6518ca122ed564e43483b6ab2315743cc879701b63aaaac7c4911d55563635e85d4ab171c5483f55898aba036c2af81071cda4c0c7254e4d8aba036c3cc855f21f63a742af855d0f321e4c3cb80db2b123aac248872100b215143bb81071c9a39d437a8745123a455c8ed8d4519420c6c1878e4b0abe0bfc8948cc89c9b39d408384910e4201643bb86f50e8a24748ab91db1a8a3284726828d217a392a650c69519422e34270867b22a2073446988611192223412884ff0aca480a726c31b05960c3c726927905fe42f41d18cc8ab130a24755558787ca07a2234c47f09ee1bf4234800108755616397875094a71c8c5294f4f82563d3c5c2558381ce1544a6a55818716)) (q (ReplayFast.packedGroup 6 0x10a481090450dfa0ba420484ef002611f400d84a1013228d43728263208e1dfc23089472b1e3fb4862824511064a1449491a3242a3a824a3d0450dfa3f8c50c894711651dfe822875304c624ec3bf8fed12660a3c4948a1923e91aee23e84290856360455486bb0ac124ee392893a9563194c8344aad8f3a1e7c554d04d146a120c2149028946b10ac7cb46e588563e5c23e86e50dba1d442148fb109063e1a50ccfe3059641124fac2c91d45246648c901b090640f248cc48908fe4082380d03f08fe4092250c42908561c0425088af0f4240c2457d543091e129424d90168e03128438087a1115e24624b0c6a10ccd22be2158429115e1ae6240848d1c5d128625086b8929f00ec4a74919885610a4aa248af9c52201624c8e368e0310ac21490308d7f3e1c7cb84851c351ae621584290d7238b471a847f1c751ae621584290d72122c24b90148d7310ac214901b090a40b232fc69307ee54122e0c6e50dda05bc708452382ae271a26ac1570dba1bb440c84d50cfe1a0cab0942489ab055c26a8523270515fe26a8aa90d06565c00d842d085e1aec33392bd0d3e3b4407389f48a47074c4dd855f03a6197c36e86ed235255843e38da289ab10ac21484d482af10ac21481570e021356291857f1232365423f84d48aff15fc291842d085e1aec2e086b90d7e199a2e0c42b143227642e046bb885a10bc35d86c18d82199a2bfc52308563e8c2bf848109aa3eea291c523085610a47c98f831b22121c5568f868e03055c23e842b085225844ec87011f063e24248848d1c2a3e1c01286b3120a41ec8458805037a1f9c7b848058036004c04c470182ae258440284810e0202d46b58861115d1c060ab8805090625844ec847d1f4e12047d884851c3a3f0c00d80131ce600d451a9201258e026478d8f430322045c38088af920a1acc01247019d3e22bc83d8e9f21161c0421f4a3589fa1e7c7de480582ae25844ec847d0856006c0098f99093a126470b8f97100a3dcc0de8098900b055c215896113b23e647d184991f2e10a46a186dd085a1bb451a87c7264a1f844028fa0946b055c215896113b23e643f38f9e93b310ac4ec8f950f423e8a4ecc9d908fa12145588faf1c421b7437287510f3a098c14f829d052e1e5c7e38f811ebe3dbc7e586fd14692ac64ec848508fa1b9436e87510f2a098c3d0879b1f5638647d4829f053a0a5c37e8f751eae3d9c51ac03b00ca34e485a49d988523e4c3d08f8492c3055c23e86e50dba25844ec87509433124c23f8f9693b3055c4b0857f085610a43ca879b13b2125c558847f1f36385c7ce86fd053e0a747b98f5500760b2c4a390b493b3098c4b0842b08523e0c7c68f8b091614bc39287531c2a0a5c7b1893b80ca0bbc49d894292c310ac21489611f0612247c4496188fe12547cc457f885610a47c9847f1f451286250842b085215fa4a3d43323e9167624e8be28aff15fc71484871c5515fe24984811c65128624d84a08afb430c6ef452d874254e210aca13076d084e10982151085055e05b81570049134e2be889882af134c0ab84d5ab32365c5568fae82af15fc00981db004214b426a80d702ae134c55e80bf0abe39ba2bfc6ed02ae1b743e3859d0afe1f047db41578a5a055c3188d5c883f10241034157804a02de269852d0cfa055c20f80b70a5a10a4482886120f635ac6dd80b50ebe156c292441f8b3a107c482886120f635ac27e8dba883f134c296867d02af1acc358868d0d261a3c348842b085e27fc568861f13b102de269852d0cfa251c2ce852d08522414483886120f63a7c42c82571ad6422c6dd8abd007229643dc875f156622ac2fd86350c4e261c5608257025235ac05a812712c2107c96080b7146a2084489810d02ae355450c4a13817e4c5a2cec4d308523e142ce84d30a460094296867d085610bc6b58861120a1ac434686930d1e1a444ff8ad12ae62766a77898a928f1ac434689d88b3f1f04ab7459d816a37f43cf80bf017a14b42ad84d30a4600944a386530a5a19f40ed84290d1628d44ec89051566133431a859f130e284c2ce89131431284e0408e1493b310ac21786b30d624cd430f86931582261ca7789f8928f10b42148529128e049c9b78257157a2184434890512b21acc84585fb0f722d2a4a3c429085e251c4ab88cf0d6617ec30885b11579251e1ef8429085e422c99687b90b6e2af2291c5231bfa10a435d86c11b2242aa291c4291f0913562ac84d489a714b4291894709a610a44ec8a1315b63e4c6c88aad8d7e1ae48554a1389a6251c318802493b31b74376857b0f8e27624f4c86311c216224ecc4290f823e3a4a3c4d30bf619f44a385491ba624144ec862f0c4e2b2c6c4898a928f134c33e89e9120a251c50949e98a8a2ab24ccc3e10831148e29684d3156215144cc89e90a4619f45098905155b41ec6dd842910c235ac05a875f0a4a154455b4a138bf61abc4ec86910c4e2b2a4f4c4d30a8a18c426a8abc8a472b6c56286850a452666558852d1d3e24144a3c94709a617ec33e8d8913d218bc4cc86af0d22262a4f4c4d30bf619f401289d997761aba4a3c4d30a8a18dc26a8d89130d134e26985450d9a2064269c4d300491356340852289a7151421484d3155a2414430907b1566374c6b5908b1b7602d43af85250f822af2269c545085210ac269873f09aa) (q (ReplayFast.packedGroup 6 0x4f1a4c1c60727c1104e1fe8412924b12242518e2889ab1a6488091388027004c26a802490630f84933464987c22ab22d6c2cb0b59077e09380b503bd1706095825087b70f6c16681e28aff39c40868e1a8a47557c217d0791ba910a60a980e51d6506a62488e2a82af49cc35640b7970a04ac0d4402189c2170c93a401b919a2422009c66f02ae006c0e986891a6a2d2c35080b70042004cac180130636277a00dc01302ae074c337801b085227e469a8687157a18446b68957119e2492214c0130d2610a43438abd0c2220c46b6442987b2074c85586a1158243ac84889868043004c0ab89ff15a20fcc01093b8803719bc214801302ae074c00d8d350d0e2b2c1ec8d6d12ae256446788a72772560456893ef14e500861ec8905121e41ec4538d6d292656042088acb0f7229cc1c290b28037004c00d802101ee0c6c18a8a3914be0acc215c40b156510a60ab842b03a634d400986910a921ac4482907b085210bc6b694930f72560c502814b0b6d10ae0ab842b0d0e004c34885490d62241483d8d6d2b062812215c1570d0e13842a486910026074c3588905121e41ec453842b0a4635b49bf8a3e8a470f646b69581131e29e41cb82f708220fc4532442ba4b203842068653040e1a1c348908527ca17043bb853f106a2424355938715ad088e324841082af055c11180130856274c4bf8905121e41ec453866f07b235b4a499581139a1ee44d88145268a2b6c1f3857f138110ae1118013085626c421483d90cde5604450907b130510ae350842b085e148a4c1cd6d292627343dc862925a925fe33793b892cf1a4432cc5490d61148e0ba8d708447055c009896707b219bc30f83970cb2148c34886af121e229c6ea822303aa34d232cc013138e19644b383970c3e19bc1ec86910d5e2414487907b114e35b4ac08411139a26c41f886851356270417b8549267a2692492c6af0d222ada111c157133d004e111801312fe006c01080f70036249440d840126aa26dc4c14925903610043c48d6515660c1449283c126d926de18c8313143d260e4f88a0c92ff004c010801b01ee088c50b831314a21e2450b9459063228a2009c0210d4a1034a1b82231422075469a89b70d0e2a5c00985fb15261a4450b86690d4a260c3c4912f15361aac3e4897f120e0e644198664936f26dc508c40d0d4a008440d92ed286d27c61878a108447260c00d8021175e2a4c5458a830c36088c4f880f727ae29aa111ca8304461a9c0ea8d351536190c34389b782ae26da54dc40d0d4a00848429437040e1e242e04a8b93062ebc21584290e9e2f8c04a8d3309ae18bc31a855b15362a5c2788a8a97c72ebc353802117c6075469a86a5081a004ca1b82070f12205c2f181570c7a4ba44db4be393062ebc4bf861f15261a4400d802113e203dc0738a6b1d8a41dc2ad8903151619b43564a6ba2724fd45288a6b0f124f2a5ddc0e922a12d2e0e9868921552b6e214842f0d0a16da4c5c3710141260e4c18adb0802206c1f0898b073a105a4c1c1571305262e2a88a729307262c6cd8551138e19bc0e986891a6a42ac4c186a115a21824ab84adb8aa22a4a4c5cd9b1316154494289c6931715444c5442d88020f4205bc42d08521dcc05b4ac59e3e3c62559c789060d2ab61ce927693b30f844ec4aa9881a4f92552cf830b8e3e42550cf731c2612447bc4a35890a3872517c40d286d28666ba91c493b30c8c1ce834a93770f641c4494786460e741fd83788ddb152499e46dd84560d32294c34f03760d22139d15121b6217a134c27304d102de34480d30a51004e0098aa1016e26dc3448a8b0aaa1a1c54b866908522a4c34884e10dba251c0f386ed0d5a3c647c38d9909a6240a376c0130c222a8236ec013154202dc4db8a930d221a245458687152e004c55086dd0dda10a43e386110f824e1c813890509fa4cea4a3c0b7136e1a1c54b801315421b7437687c70c221f0475340b780262a8411180b6925f157c8ce457fa6fe2692009c81904461b342ae855f154a004c73e80bf018226ec4338a2e80271b342af855d002600848c0857f01ad24660738ed0905f16f47a0477f8d3617c2250c6a10be1124e1ff92fc8447088c417848709261dfc4ec84a08eff088c417848d09261dfc21487a11f1120be214849308563e0a249c22309021264249842b13b23e623bfc223085610a47d184811f251c0634f86e58d061b2235dc6ff1d01128621584290942405c24f901289431234243901c8447128421584290dca098c51a822312320a5c35d8feb203e406c48c87950f361c04811852f0ea624ea35dca35044611fc7d242238d761b942508223053a3f9c51a877f00ca1aec3728223155a098c2149029209e118443a80fd12861e5c828477f8d7612843728223052e3fd235dc7a10445118616588b2886b0b2c7264223955a28d43728263094210a4111846120423c0482286fd15521e6482387250ea614dc178893f12761dfc4998fed086a4444149828f200642d47f14461946a120c2148f868447006c2508aad146a1b94131842900421aec27780f908c2120c81186f5128e409450c828f1fba0b2c8fa892f105e088a50cd0250ea61c8417482631fd601949038244928f1e6481444618042006c07c8a3508c21c94394904705fe3fb2230caad0042006c35d80f901ee11843cc904c88c3) (ReplayFast.packedGroup 6 0x389e16682cb1cc9383e164924a9bd719bca494d6f8d2628aa6a3ce270821350630787cb0fdd16ae0ea85aa9a3f391c7a681931e6529e62028219043a06046f54a418c3e1a443574a2b8c2238424f2c3f307de279250ac69b0c4a1b1244ac6930c3e221e33786ae8d7f536c4e446138c323d3a2e9c6131c2116ae20690ba8b4b006400f91df06e24ca223cc5e30c810e8e0b08f4a87371a4c867438185e20bbc76d43438ab65082156c79d29e90a9e53c86be844319cc27092d8806708640088019043a085c00f803304420a9c15687b90686101c1bc8d6f069a03540d58e6901321d3c3f38e7286870884153950e855b101c15682a70442098c01986df04320044377821d042e007c1a9837b06f20e8c06a8e651cce1f1c2bd83430b4a168472d8e6b1cba1c14258887510fa03f445891e1087a39b423e9218868700cc008801f055a0e8c06a8d4704360d4c11082a7043a08641bd837907a239a473382171cca098c73883431cb6068c23c817520c607241c08e6d23c2220c4439111112a46dc18d839a88f3258c69e896c8747004410d8019003e350a156c2a70066004400c801f1cf235bc06a42a7873e0886008801f054e282c11080d51a3d08861538a0b04420c7451242a78066086c10e8319054e351c18d8a1507f60f841e842a78022007c06a8221063254ca110c1d3207900ce1108033017a02d42038d7921760a9c4d383e506362932153c30f006508862018219043643ca019c033080e08849fd8407055908868188a0b00660e8ca928a2480670a9c23c8a1d006610144ed80f501ca3afa019c219054e3d8410b8f512062282c10e835306f60de40198875222203f448f91e11ee6486423e874f26123de2019c033044111e610b82a71ea208647b09031141608741a982e90806372c1bd84791106444411285ab1ef511e68f082431ee61c8c08692191ef212f470942a7a0620e147078a0b054e11e420185ab8432086c8c5878f060511e670783850432087423c89db03aa4fbc2028d7d06f625b41cb8a250dce086c37783e11b4511e67078a1d01ca07cc07a8d632a4a28941fd83e121750a9e1c28219043a0a9c203837a854f383c1c282190b5640c4505821708f2025415344799c1e0e1410c85ab205a29043738019145611e42e98f6508be28da2e9c3851c1e16ac10c821d1afa276c2e980e7146d174e1c2821d2062383c5058353043216ac6be80190dce40b423c8d411b96054451589db14821a5c3e481f710e221bc41a90d10ba628da6a0c9db042e287407a80e51d963b0c75d8d4123c140b610e923e8b57383c1c280b50dbe1bbc10e8217205a0f841a383490b56049c3dc81ef1dbe268a816c96d072e2892707d02d207e043410b82c91c1d40fe00880190132025c1c2874f231540b61c28219207e548c818902d043a085c82383470356543a823c0bd07c20c6c4d9504584320874a90503f816a4e7a81ec3fb07ca42ea818c319016a347e13182190022086c00c821722aa0c741899031144a28742028d1f0606025c3cb94f4a0630c741898a25143a0ff49fd502d941602f44d050278f12205a812c36924b14086124911e8b3f18442cf4ac1860e2b041804e298d7238a280fc30728c60da280ec0150016035a6dbcdb703f1406e0a2907ea0070c8c1d0834a9fdb19ec05f8cd29fd719d44464fe39efe3ddc3ef8f789fbb13fc327858884e709cc6b44fd38d2a153c22f85409f97155c3594fc782aa1824a8147098e1243627dec86b142d3e7e1fe90729f3b18243574f8b87ca1a0c4148f8b20d104e68408d8d02713e6e3e887cd0de13e3622f84a69f17410474090068bfb17f42b286ad244a162a7b7c69d103a10044094f63824e218412b4f55a0ee4192433c0b510cd3cf6350880e9e370e5c1ec85229e23218483d8257213e1ff2753d56722713a7e34193a085af0b4c16b83d09d33024c04680269d2f09bc4a14e81815201140094e3b869a42742804e33806e44441134a6b832629aa715c07308e9384633586ae9bfb07ec052c257014a35aa6dac3d9265a42544dd4da3a4ca1f5a3acc7591b3702b427640138026420a6cac0131e793646009956a9b03004ca4b4d75802654a26b8c0132a9935be00993689abb004ca234d4380264e1269fc013212534e6009940e82d7004c0b548f9802623e21b4c01306d134d6009928c9a67004c9374be3802652325a5c01323592b6e009940a95af004c9ba4139802604e2568c0131add2b2e0098db49583004c69f4133802604ca55ec01326e51e0e0098782956f004c9524aad80264fe254ec01328052a6e009917a8de3004c37840278026009a54bc29b29d92a4e88486e109d92a2e03692369507012c94c4a7994f2385c2408e1494f3126c2478f8294e7010c22a4a6b805a01540444a6580d60a5c9084a5f8e620a5c5994a51813200fc0f84a3f85263a0a51ccc7f01ce2f92514c721260d287e37e803b0596507250bc55120d528461f983d70ce2556c0f14a0d8ada18942d7422d80260b8c16f80a904592816200945e93ff0b2c74b49f987960f041a341cb9e72384c0c98f10818b004c0e580c493e30e8495d49df8b8e3e5a4e9c3d72b012736202816d07424b424e3c7c904c127069318904936f1a7440749b1880e20524d5c6a1269926961ff9354933f1f04ab2498f9fa609e454e49878756)))) (q (q (ReplayFast.packedGroup 6 0x4600f801107c6551c3af80dd043608742164011803e086c10b906f02be007c0118031077a0fb410b875f0432004400c8773062a29541ec86790ffe0c744ac8a0f114e10441c282a123161d3c35f809880631d7c3b9803101ea0fac0194031843a086c06e8a5500620f441f589a680670fc41d1875f1d520e1405c4031817e3762011c15f003e00cc16d8031004603d63af80dd2175008e4bd8a4d0032008c20385ab14d2061407a842913d900c616d80b50ebe376401889b3150e19e407f4033803e086c10b82dd003e1d7c3b98033150d03fe07f8955119a4df454740ff843a085c3fc87b928e100ce33c83d307d61ffc8c889b2806302d40698dd91365007e5d78a25003e282c1888030803f0b3c10c801f1f02462c7b087951efa0bbc018c15f1439007e01983ad12da0b3c5d78a2504320064011801f06a60fbc0af8a1d0062276c0c281531e6e0bb407f8eb28063004410d8019003e10342d58d4307a628dc4d184110062229433e8a45119e2902167cbaf144a0e2c019c03314410b1603089431f920d747df415f8432086c0af420d8c5a4b4a0e8c7930609061e0d881bd0be5057e20590f280630e8c33e815f0062061c312837b070a1b7c37787c7004600440a789c90c5611642fd81d129b61f041f989410f920b120e8c67d03a215741068ea9196e334a106c3f307de273c9f78a74830f057c01883a3030e0b3c10c821d0a46258c10682170dce28842be899b14d91b9e1eb83ef189a26b46a345238a460e5c1c589768a47086410e8963041b0ef4106437b8dbe004401186ef042e053ca3742cf830e02e41d1420d8faa0dea0c3c3a3006208341f681870d36206440942c582be0e8c1d389ce841b0e141eb84111a8e22843dc886120f6095c093907f13924cac4cd81d1957215f451d418782be00c434d840f0022008c10e82170faa266c40c83b1030e07440a7834f077a205436682190022006410b855f013237720e8c6eb0dce1b7c377867f141a0b1450a41878d3636fc37586e70dbe1bbc3e3833d0cfe15b450a82c50b61057e01883a302be0e141d0818703a2406c3dc820c858b157c6ba420d87ae351a0e8c03102be0e8c1d08187070a0f5c36f86ef0f8e074433e8411114221840f0812713920c6c51d41d18062057c1c283a129b6061e1f693e513c9057e01886bf077a4f941f389a0806300c41d181d11032061c4de815f042e083416289fb14b64e8c56642c5862a50644f0420d9b5a21b20e8c9bd2a49061e37386ef266e1f5c8ef415f87e60fbc1f889e1266e292a05cc3e712c500c61d180310b5602e41f3896d137a0c344b840b9874600c41cb840d0dce1bbc40c91df0fae474c1b88f8080631a7440c89bd02be0e5c0af867d07ae07343738219041a0064377821d042e007c0c3895f13c20fc46a3841119a63aa43dc87bb113e22844308257024e00c4094834f13920ef44ed8813058a0b3c05c90e501fe1f5c44b8fe11da620ac1a981d0830f0f5c2918dd514ce227c83b91391599057e0118019030e0f5c106895d132625a41f9869713aa3754a6d8db7113e22840ad815f20ee21846fe49d5870a0e2c8228976939f28046c489689393087410b920893870e7c81049ad8f7222847b1834c93434feca924963843a085c1a4c3491b5e0d1a35fc21d042e2d5a2d2c68123090e9e40c91de874716944e783a714f226b41f781d513421a741d18963072e1bac00f86bf0c4a19fc2b6866709da266e34e8f32874f16944e789a10d3a0e8c4b1839707b2266c1f986bf0c4a15b41d38dd5113e41dc1f98db7227605444d687d50be516961d1896307b21694875899a8b4b16ec4d0869d0746258c1cb86e70dde103440c89bd10261f5c4e189a70032007c2d280f91dc926f634e93c293430e8c4b183d90dce1b7c377821d1342273c875899b03aa10346ae831b134526861d189d512c60e5c1ec8219043a26844d68a79080e1f544cd838307e605447a549a18746258c4ea861f0cde26ec45288cf0d5e1a444e143a78d32270a1d1c3a7135a0fbc1c586bf07462aa44cd83a30c5226841d389ad042e05141a687b91cf227542b686a107160fbc1ec86e700323d4432286791b6e26f40a88f4e874726841d389ad07161b9c00c80230dde273c3eb87cb1392063c1d1899a93930e9c4d6838b13421b9c37787d7139e1f2c8088217043a39940a2834707ce50444d182171fb61e441658fc493430e9c4d683d91392273cac0889f20ee30744cd85ab075a0f9c4d0831713453dee33a87c10c0225024e4c3a7135a0e2c1f783d9139205440b7899b1ef619146db4f7b87b20e9c4d683ef071627240a8816f13363d2c4ea81ad1ea30e2c1f783d92b021afc450907f20f6245a7a5c6931b6d27261d38f4b13aa26b473c87b90f8227240a286290dce26ac2da8a8b038139e61ec8e791bd53d3e9a6937722113d2e1d383ad13420c5c18889a3134e20649a84e7992b2229cac043a79cf20e9c18e89a09cf339e481689ce96af0d1c0a28b569cf3086410e8e7913360e846be4e79874239e2799c8191b7d3b2e3378deb21a64ee273cc6df0dde085c73c89c90f8e19d42b28d6d0f8218041a68953024e4de273cc21d042e05141a383bd07ce268c0f9830d27f6269a732c9ad139e272437386df0dde1f1c3eb838b0f961f048074e5d8c561b3272dc69d2295) (ReplayFast.packedGroup 6 0x9f417e8fc50d7621d48ab84291f5a24546fb8715047d09be38c804f00563f046d381071c3e09bc147806b1b8a4a5c7d0873700be3f2429b958f08fa476c08188b91cf624d46f1893f1f8909be0838e1f0e3203840158fc11eda0bb4866888911760b247d084291f5a130c48a826e859300ac7e08a8b09661cd418282c91efe11a44bb84b3104911a67bf8f6d00563f047908f4706fe06541aa87e7164a3f348b081c285930a64a83429b92e23ee2123c1071c3d00ae0158ecf048e3eb496f826f820639ea123c02b0403042c767402b8056019c100402b85923d74015829d0403387c0ffc247044100ae1648f5d009e00ac7dc84c52226369c96e91171f424ab410081ff1f5a4b7c61584691cf5080639592ce83ff3db47e481ff218a10243b9917d256907fe177852f19ae311c245826d1c3e02267418f7e8057445c7d082c91eba12f470f8da725ba3db41378f21034200ac02b85fb1b0613942478f470b76022441d80fd0bd63f241378057011220ec07e91e106a645c41749213040207fc3c7804f0a320a6c0e492548a3303f48b882e9255a0f9c93d836123f112f6027829d099230aa164c15d1eda0b247d692df1cf647a4234c10d1c3d0b260ae8f6d0592044c70f82970086026a164c4c912d908fe11f8f7e84cb3ee48b0823f8fce3f32112c1ab1e4105761648f91044a387c0ae8fa1097a3b3c6ad8fc904ca3eb469b8fc1008612cc036821f047e22f4234849f1f7112f6132810b1f5909961128e1f02ba3e841648f911a6e3f0437d82650a2a3f1416584bd1d9e507c86644bd844a387c0ae8fa105b60b247c885151f8a34dc02184b300da099410f823f18560a8c04c81b11e8e0b144ff8882859312f41648fac897b211476782251c3e05747d082650a323f24981847d097a0eec7e0929f1cf514664228ecf044a387c0ae8fa104ca1c9c28c83bb1cf600f49408fc1097a171228cc15d1f42089470f806d08fa12548858fc085932114767803b044a387c0ae8fa104ca12dc16d8fc11f920b2447e8875222203f448f82c524363d1c24c8e5f1f710b2616082cb05923f1473d8519238121160ae8fa1044a387c036821f047e01740818e7b007a042c7d684b905b63f248868fc1117a24e47dc470385b63f22295cfad096e14aa112c703044a3f02381c7031f221c1402b8723093a287c49b81131f8a3f24394c7931f591c0e02b815d1f4209941128fc10e461c0c4a190cd1f923b3c98184ad04411c0e016888301fa44444758d490d7611f42eece7b05fa3f12295c1071d9d08960ae8fa1020e3b3c25b822182263eb20aec15d0442089470f848b090a3eb47c88247a5be2432112c22108fa0574394806504ca08947c8803b08fe12047d68fb9236a3dfc123888322222402123c245108a4afc1748ecf1e8e019c91492c6844b0574385822108fa010c22c857b04ca08947d684871f724b1c8da916123ba3d1c7bf8fcd1e4200dc08b81950e0508960ae806504ca0892110c15d00ca09942958e1f0bba3eb41108f91044b145496f8fc51cf6089443a80fd12861e5c7e4422182ba14ac70f85dd1f5a133c22e8265048e0882295c1131f5a14ac486c10d1cf514ae016815d04ca14ac43a89018d761ef63ce8fc48a571ca403280fd048a21141748ecf015203ec93d806f23a905767e087bd0a56387c086815c8a573f043de87290bba3eb43ac852a8f7b3f043948265043e08fc23e84910912120c2468e1f1f5a3e447dc852b008622f46a4806710ea3b3c07e88448a573f0410f823f1cf6057423e84910906123470f8f911f7200f428b88bd203a07d497a868707d6168c834415d9cf61bec394806504ca36943de8e1f005a23ac07e890d0a563b3c17480a901f201bc7a3924f02ba0222475c6fb23ad1ef637d872904ca475c3bdc0fd258a433476745dd8e5209948a28ecf0bba3f0437d91650eb224749628e7a8bbb099493e8fc90f2a3f42123c2471e4212c4953887510fa3ee48ab88b122ee34c42dd857b036618fa123c72900ca353444188b7048e23ac8bb45c584ca252c1108069258e02647dc81ab0ef508867d0826504420a7c8da8fb906b317d42de8c6a84433d1c38282651b4a3dfc480924106aa220c2ee90d72222170c2e28d3122e611841ac854b04411dee9538f2088d301b410f823f1a6e12cc7e0809b01321bec49b82a3036201847a344378fce3dfa001c4f70ea61c7c24a86f9084214bc3bd8469229e45cc21b88b7000600e47ae87bd12f73c84498c3451f991dee2978753115624c43bd49778fd63ee24b8c7eb1efd25b60898e1e92d3002c23a4963815a1434898451b83a61a842b6851b2455257e22b845912bb144c2849168928300bc7454897801e002c0c5476d80824b2a3acc27d1ae51b7e35086de8ddf0f5c44f88a120ee2184832819703c10d0e34283428dd700e49af46b9891e1ae2373c6f523e9167624a859c8dbf05d48e446bf8cfe28522f5c0571d2d16ae01f8de48a63102c81345238cfe2832288c4d114c910b614985ea8853122429843a3878e2f8a1bdc5110eb10d763b693e885b712e48f7415d84ca0572167c03d18c90a866c690ac84470e1c56541dd8d0a077210ed42b14f9086e11f8c5681ff0fa46b840f5878a515205cc391281100ce34a931880631a94a5840238d423e6c409401f85664e0200cc2230d5d)) (q (ReplayFast.packedGroup 6 0x46c0db8e1f00563e4423e80631f7212044a58fa0823706dc70f802d05363db2031c47d00c63d74386811b2b0a3e8208dc02d1eda046c7bf81b71c3e018c7ae804108fa00ac7c8847f1f5a1e5c6158fc91d9e14dc136802d036e387c7b68f7f23863d1c1aa837f18a9046e0db91b51c3d025e0158f9122f20d147904063850600b60158f91005a0a5c70f8063090a125c2958fa080c7018c790802d05223d7414b8e1f052a3dfc10c810d1cf6046c41e9111012e0daa08dc10725d6046a04bc02b1f2200b41488f5d052e387c01782951efe45743de406380563e4401682971c3e0a547bf82911eba098c0b3887d107e041c76780631f4212dc1b54063890a3aaa016c1ff1eba058c04b80631c3e00ac7c8802d1e4200e40838ecf096e3e84242805910ee1ef20ffc0631c3e369c08681071cf63b3c02380712531059e13f84b082c7018c1b5409780c6387c0168f21033e064c7bf912b1e8d018e0318e7b012e040c767409780c639ec0158f911b4e4abc7ae87050e6200b479090bd1f9204447d684cf0f3a3f1427e9215125a22c48df86eb1f99018e0158f911b4e4abc7ae870500d628cc3988b3308060d4c0168f21007a086c0ff90bd05ea2b449438fd7012e3e8423e84d102ce3ee47a3806302c5086e2678dc683ff3b3c01e806b1f5a086c0ff91ff1f4107fe7a3805b00563e446d392af1eba1c143988b3306a601ac0168f2108ba11fc0b18fb909a228fc0ff809c82c716f40b141ff9b4e4abc7ae802d1e421cc47bf81c303fe13448df8fcc843700f40158f911b4e4abc7ae8731166601ac0168f2122563dfc1638fa108fe49840d98fb904f24a9a0ffc02b1f2211fc13c884e805b00b42dd81b71c3e14441618fb90b5616f20dbc1b7044100b601681b78f423f42016c02d0442387c035803f036e025a016c1ff1d9e00b412341ff805a387c7bf802b1f22369c03890bd15063f241428f5d02263eb425b879d1f423f1424280590e4a11848ac846a805b16ac0358a330e622ccc2018da7255e3d7401f8f7f043200ac7c8837d0652009c016847d099e3eb40858ecf015239ec13c83ba805b00fc7eb402b83fe387c0168fc1005647a47b6402b84d600ac0168fc123ba3ee40ff8e1f09920b242dc85bd0bea3d1c0ae8f5d06723dfc136821a859300b47e081ff1c3e0a6e14e8264805b0a6c7ae81ff1c3e00b42618fad098e3ee423e826b1f421c8401582c9123a455c8e684291e8e3b3c0ae8f6d04323a043ac8e7a85930a6c7ae81ff1c3e00b42618fad04d644d47d0429b805624c401681ff1c3e131c13a426b83fe387c69b84b3005a3f020ffc26b03fe3f02140c7e91f9909ae015802d04d634ec7e68221097e09d2135c2210a2e2432132c15d1eb9046e7a38e811d9d00b601592391f9a1f9c01592391f9a00b47ae85db0b4609d2016cf7f04ca00ac91c8fcd0dee0134135828102ba3db41498e1f005a046c2d1913326ce13bc7e286bb059621e4888892b123e1d9c3698744823709ac1498e1f005a0a040158fb902363d1c02a819b021a21dc2ee411b8432013408d9105035a01d41b6818b004e1a8c14d859921f617ba14dc04d2266469c8a3428184d60a04141c15d1ed90a0614982831c3d09ae1358e1f02ba3db4140828389220b22140c265005648e47e682810b461f046344281805648e47e682758fca3ee2135c02b036e027a132c02b04ca3dfc19c8f5d050609ac70f842d1ed90996131802b05160a0413a8e1f1eba3db43b681450bb508fe4128f46811343ec7b6403784c60a1c044402b806e3d74132829b098e08fc7678067009e026c0158fc104ca0a6c8b08fcd006e3d7414c8436853700ac7e08fb9006e3d7414d833b05190a6e14d8fc0851b1f947e64265806e3d7411f8ecf00563f046d38e1f04ca0bf47d0828d08fa128c25285db22263eb47dc859b0a121754715428d9eda387c7e0836b05da0a3439a8fc886d7088470f42fd9c3e08840158fc1092209947b6805705123c8401b8f5d047e3b3c1468fc90f263f146e08923021a0daa146c057009e24dc08686f51cf63f1428e82d9232509960158fc105123c8401b8f5d04ca3f1437a828d1f921c7c17e8fa1092201643a28113021a248c7d6836b9cf620fc980921f1f710bf611f8ecf0e7a0bb4110428d84ca3f140158fc1006e3d7411f8ecf1e4242f41468f7f05fa3e8498184af12ed0bf614484910e42210475542ed895a46ca137cfc90f223f42132c02b1f8200dc7ae8221009e34bc10fcfb90fca1fac7e6833b1efd00de11f8ecf00563f04790803704fa09942348fc50e22087c48f91111a9223f473d82c1009214748c9421f9c3e3f0413e821f04de3e8210fc15d1eda3f0413e821f0e7a0bf4176873d00e2086485e92790eae0aac1b590e50f22008a234ce1f02ba3db47e0827d006e087c35d887d222220fc48f826f1f421cf417e930714d61c7c7a38fc9217a353c93c42fd88fa46ca137c491145109960ae8f6d1f8209f4021826f2222247c17e8fa10e4209949838f7f08fa0a4c61542fd80e24aaa137c27d1a9223f435d8e7b05823f1428e91c0847f00ac7e0826f1eba1bec13e823f020e387c25984c31f423eb421491cf22c90bb68f28fc884cb1c84983848d04c908fe1378f5d00563f047908037048e05747b681031cf608fc164d0fb1f4108fe021815d1eda) (q (ReplayFast.packedGroup 6 0x1cf408191b31d9d00060008e1f0442000c7b6809d0002387c0158f91005e00d40838ecf00e200b47e0891f21ae418427791110432369c0298a5908c239ec7ae80a922fa011c07c840906d2460c06c82f507d60f44090811d1562081a029c54500063db40008e1f00563e440178035020e3b3c038802d1f82247c86b90611d3a24748ab821900ba1be46d28fc50f263f2438f80531f4212d47dc91791e42043473d917d1d0201e2029c6731b92351429a85330aca043496c4035806a3ee404e802d1f8200ac7c880011c3e017437c87450e423e8425a8220806b02740168fc100563e4490d8fc900063db40008e1f006a3f143f58f7f00ae014c02a8ecf1e8e0db493c4057805a3f043f58f7f0002387c04e802b1f2222b4790805706723d7202bc02f059621dc30c924a806b00b4015800100ba17ec3c984dc800700ac7c880011c3e027402e802d1f82015c089815d1f5a3d740018fa1096a3ee445687e512f5000e0008e1f005a3f04391802b1f22027402e8da508ba0d9426c8003123a3a2421d80fd22ae3d1c7bf90cd1a8a06d47568ece800700b47e0809d00c5000602e802d1f82000c7b6815d1eba00047d684cd043d00060008fc500063db40ae8f5d0082085c0168fc10e4602740158f91195201846c38e7b1f423b3c05482d900da47048d1851f01fd00060168fc100063db4391809d00ba00ac7c886f90e8a562448f891d1d9e435c0338a591cf64b140548fa109723eb48a7800123e2294a001c09d00ba00b47e0802b1f22369c03580030e3a1c847d084b909763eb47dc811b006a3f1427b85ad1eba0a3c94b8717051900d60168fc100061c7c13740038006027402e802b1f2200b47e086f90e8a4a2448e84ef22ae00d47d684f719523f1473d809709763e842148ecf2502470416c8f5c812f00ac7c8809d005a3f0437c8745006a3eb46548e7b123e435c7dc87e51f9a025c7ae9281040100d60158f91005a3f0437c891f21ae027402e84cd1f721f948bc8fcd1e4235341a28f5c800700b47e0802b1f2200d401c803b1cf63c847ae828f068a378c7e68fc5000610da04ec167013a387a0b3c02d05123f0204ec02d1f8206dc04e8fc502ce3db4131802d1f82369c6f180412a3e39ec6a982d3050e3dfc41683670206508c17d8ece82cf00b41388fc0813b00b47e0828904e209f41438e1f1eda3d747bf800386763f3402e802d1f82369c19a825f1f92000c7d084bb04e9000e0168fc100ba000c7d684cd04e9000e0168fc10056000c7c8405d82ce3e840158f91005a3f0404e90d703763f3402e8e1f1d3a15ec0838ecf29c246ca0ddc1ff005a3f0402e8e1f00563e4404e90d71d3a15ec2fb87e7222a3ee47bf8fd11e421b0c0dd8642811300b47e08723011107fe02e836a82cf00b47e0872100563e4402e8e1f013a435c74e857b05120d947dc92230e42016448e892322ae20fc6a28e630b76064431f409d923e22dc41e802b1f22017470f802d1f821be4144921b020e3f2476793031f420d9402c872122ca3ee42358e631f5a16ec0c886410d863f4202ec02b1f2200b47e086f900ba3db4035809d1f421c840b381ff0436089445b891f22ca486c7d68fc90e6e42f47e891ed04ba3b3c361805f08d616ec32081bd03664aea112c02b1f2207fc02e8f6d00d6086c9088f210072059c0168fc10df2435c888843d222a15ec7e682251efe0cec7198f5c844b01ac0168fc11b4e45347ae80410e2e538494b421b80ba3db404e8fa102ce00b47e0872100563e441478f5d143e3f141498f7f0fce3f3491790d7222245cc69888b309de15ec16091ca83ff00b47e0805d1eda3ee40ff829312e107fe7dc811b02ce00b47e0809d06b24ac44b84167805a3f040b381b784fa3d720b3c05d02c7563c7b6403784fa00dc0208f5c823700b47e0802b1f2200f401f80411cf63c847ae85811c1d0276044805d805a3f04138802b1f2200b47e086f9013a3f1402e8fa11a963f243948061805a3f04391802b1f221be48b2891d19521dec73d405d80ba0184767405d80563e440168fc10df2361c02e8fad126e1c0a030c06d02ba3d74020802d1f8200ac7c886f926063f2449b921b00c2247c7a390d71cbe3ee48bc8225013102760ae8f5d0082085c0168fc10e4600ac7c886f90e8a247c48e90d701fa296473d809d1f42541c14c8f7f219a47dc7678f471d024b1c79088a91f7102760158f91005a3f0439186f90e8a247c86b8a591cf624748ab80fd00ca45c48ed92c501d23b3a031c7230056488c7c8402d805a3db41328063023606dc70f802b1f221c34020887b1f42058c7dc84d102ce3c840ff81bd067602743a88fcd00ce1cac88a8ecf23a23f220ffc1b71c3e058c7dc91c31e8e1344031811b005a3db47bf837f06aa09b46284167836e387c0b18fb909a2046c0dc809e82c7058c790833902cd058e0b1872b1f9206dc70f811b10f63e84020806303fe3eb42678c2b1d9e1e7490288551f8907fe0b1872b1f9206dc70f887b1f42018c0168f6d00563e442979053116e435c21c84f709f23f14abe8e7a82c706dc70f811b10f63e840208063005a3db40158f9102c60ce419d8f211f9a4454455915722ee4a3c2de41639efe06dc70f8163099e3eb443d8fa100c600b47b68fd10f2a3f24297826d09e5059e7bf83450501058e08d92cc80c7) (ReplayFast.packedGroup 6 0x272a27bc5fb0c4a13bc27b82d10842108c1cb84f90106154c25388c510ba4ecc67144f985b62aaa27bc6250d06074c40c82d10842108c97a84f925de13da27cc8190842108c4db85df203113de2ea901889cb10842118fa309ca3e4a279c69705921074aaf44e592d21152234c0ef0859118623d84231f450b462af82d0877f06043ea949486cf152c21b43598842109c33b812b13d23162168c2d10bf618c41ac846905b64ef44e543598c6e18c431585fb08d2109c21281cd0cfa11840ea82db15aa0c6c51e84f909e50b462348359077e0b4491d840d27ca25948d889cb0c320b6a168c69b05a20d9c4ce43bf9cb611a41ac82d109ca075420693e5077e0c6c51e84f3114221849ea899b157513ce18a89d314c60bdc53b43bf9ada1f046c489591a7a25bc453831513a60efa272ca031ada36244ac896b114e274c4f384cf86460e8491f435988d20b441ac8a071cb613ca1acc69f06b246a427243598d3e11a4267914b15aa35b416d8d8912b20d64453933713a629ea267c46909ee07542d284cf06364f5443088691142256418a89d31ada29dc51e82f714c513e644f88990d2a2b22267c4cf157513de34f91a884ff110413f87b91b7a195c3af95752281139623482d109ca48ec50384f3899e280a272c9d11396133e30082da898f099447485ca897b2afc87e8a4289774dfc3b284a392aa233428244698abe11a48ce42ed8cfa108421382ec88d3157c23484a3136a108421385fb0c6218dc54a897d0cee0bb2251c2d10abe11a44f7826b8d0649648ea83e9254209ac41444698d3a0b442108427084620747b787c908d2482c8d486cd0cd21a0c4e585fb0c5626744e8904102a2173c47387c111ba161a230c2d112d60f7c2fd8631140611849ac8b8488d33dbc3e4881d0d3a0b4490591a90d9a1a042fd862b08d205448ea8a0313ee1184ac988e488d3109c211846908c22aec56a85cf11d211ae43083b688d3109c21188dd11ca239c43485cf076e2afa230c67d0842109c3e08586887b237c2c442ed8f820bb46e6443b903e4d5221cc69f0d061b2a21bc421084a4f5433d8a12885b108c2128699220607ea214c6b502410efe4b982f712f10eee74f89c486d31a5c0e78427084a180c7f5836883f3073c21384250ca221cc0fc437f829641fa1b6c3972a610dae0e78427084a1a5c307888d06d323a416443678d061b1a1b2c39729b50b46168892e86b32654300898c8653226486342fd8d0243c217dc3d9039e109c2128899113e25346ea87e929250bd64ad889a85db4c9c43142db8842109c3e0867522c635b2168c1cf0bf618ac318863705a226544c682d98d2e0b2e33a82ca85a318ac31882d111be0b642fd8697059223c4439955f05b619a417a8a950cf20bb455d42f5839e109c2128fea85db156490542db8d2e073c13242d98bf610842138ad505a71f0433a858685a318c431585fb11d20b4432282c90cea2b52168c6310c560b4434c8697159d0b4647485fb039e0b2456a82cb8842109c21287c1264e2362164c427084605542e542c78d464d32162c3e122e90b0e2c686470b1d0a6e1689412852b1a4400c428f8432082a146c61f16890a1e636814b07d2515c1688346850b0c04a7140ab98da0c8c1f4839f232e42840558285043e494a142c323073e465c3fd802685070acc1df832905be42e402380268503039c0fb886b2669099621284271119027622086350d0a05049a1809d247a15c42b7815f019209943a384dc84ff1a1476f908b024e255ca1d923c84f313840fd886d10e22324425883509fe0454242853a84eb3dc47bc84831ee509c61ec93d9292509be34f821f040d04ce1f581ee80cf00f40339183026650b2011c94311164852008c011004509ae0088e8084cb004474c425f80223e6a12ec011204904e60088138848f00447c5422d802208b2009c011002508fe0088d94847b00446c8422580223602111c01122bd08860088d3e843f004469c416b802205aa10dc01111f108660088368842f00445a5420180222b6a0ffc01115ad06ee0088222836f004455e41b580221e0a0b3c011156d058e0088aac82bf004454e4133802204ca0aec0111215048600886f0804f0044013411d85ae08f208dc4e1006503fe0a28635013b0d0c3309376812f194c10340898abe1b3203cc5950c7d00460088baf02be549a031c69f1bb618cc3d0914a80c319fc31f40118582004202ec67f0abe18c436240578cde285a02ac3e724c9014e34f89bd286d012e40c8e9e806f090476d40358ada18942f9402fa13a012c2da402da1aa5562015c2a900820a8a001c217004e0ae454d92b704b90006001802d1f8200ac7c88001093a387c2418fa100da12647dc847d006d000e0168fc100563e44000849d1c3e12547d684831f420b6c7e4847d011201b40018f5d005e220c4428929126a3f443cf8fc5242a39ec6e3828f1eda0bbc6af402f805a3f040158f910002127470f84951f5a120c7d080031eba0b6c24c8fb908fa00bc2f08f47058a058a017c02d1f8200ac7c88001093a387c2418fa108fa48ca001c0031efe000423e802b1f2200b47e084831f42022424e8e1f00da12647dc90fb1eda4804790914d10ea03f495f823e800700b47e0802b1f22000424e8e1f09063e8403684991f7211f40de942d1cf64c547ae815d1eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c922421586d200c416c821514110d66257863a85eb234429d42d985b2477c21191d508f63e8a16cc81b05a2085634782151c210b4601882db153d08562c7890483df05448ea4031842a07bc2bd803105a20d6416c89d1087a0daa16cc42d05b208540f7857b00620b442838f6f0eee1f2428982f5077610f6449863e87770854283877705b210b47b787c90a260d644e242f586b20bd41dd442d86b20bd40f782d10bf60dac2ff8e9f13710dae1ac82f500623a7c4e8435983de00c41688359155e18541ac842d03de19dc2108427087a0daa216c21503de00c409593b113290dae1b5835900620854283877705b2234c5678423084a14f434c80e124b2281a1b5c359006208542838777039a0b640f78427084610947f588d30a722b3a1acc359085a1a5c0f78677039a0dac10a442d8c0207ba1acc1ef05a20d644f9860108590d660f782d9042a17fc1ac842d842a401c07081ef08460b64212904102a2355c33b8421084e3dbc3e485cf11d2237c2c4812b276226221acc5071ede1ddc3e4851313f90bd640e821485b308542a282d90cd2482a16cc215103a00c416882d9155e151436685fb042a3dbc90587c90d0626e40e6852b0a210b662a2821524161a0c34082d90a8a1b342fd821505ea0d6434a836b9ede1f2428843598d02154c55a42f580622afc2a38ace85b307344df85470b1908561ac821512fa0b640e693b513690b660f7867506b200c454c82d1150217fc16c89ef23aa05441b584c685b307bc018835915320b4454085ff05b108561ac8031153208544da81cd03de19dc095842105a22a042ff84270b122374212836b1131085617a81ef00620d6454c82d1150217fc2108427084608544f791d502a219d42c488dd11ce172c1b5c69515210bd63418127254108560f7803106b20da454c41ef86b2085401882f5136a2a541b5938f03dd0dae10a835905ea012c4da42f586b2085454881cd06b208541688a810a9e0dac4f7867d05e90dae1ac82d1042a2a042a7803115321a542138423084a475492c815101c214ec46a90d10c16172a10ac42d08d219fc01884270846109434e85071ede20743bb87c90d961b242a285fb0c6608540e784f906d61a64289853913a2234c33e888c89f3073c4ca89650d2e19f4288436b903a19fc34e86cb0d9217ec319821500622b3c4e2867d06d508562a2803109f2274433e938f042a2afa27cc5451ede1f2428387770a2613e44c44513884e108c21286950a724f9c2e444f99ede1f244fe82d1084e108c82081510b9e23b44618aa70a8a13e2288c42708461462234d3b1085a272c33e84010d3a0b44555803115aa26341b58511140510b601882d1085a2074449863f1d3d10b640e8e9f0d06482c176c6b70d06491445a81d30a0e258c2ca4031806218b431285fb08d2144c176842d1576261427c88c10b1f237c169442d85da144c21680310c5a18942fd8421084a163c4c684f9118223242cc89cb116a02d433c84fe8b33108421280bf0cf613fa2c7c0310bf619cc2c788e305a5163e1768513085a00c431685fb0842109446188cd09f213fc05a80bf116a2592176c51308d210b4018862d0c4a17ec1688421084a2a8c4c08aab0ce60bb416989b911c6163c45a451385a211a428985991545144e23485530a9e2ad2234c681085a1a6c40f855d0d950b4e210842705a510b61ac82d1150210b42a78a90885b0d645488359085a27bc01891d50bc60e9a216c359085a26f4527442d87f211a217ac42708461094073869905e900c61ac82d10a262a0401889ef271e20645448e9f227e19e42a9842c80630d6416885131502108c554803112fa18847cb45138d36144c40e86e48a271084168851309de166c40e8fbb1f264c6c89684551f86010c2528e208b37144c16889b90afa4cfc51645998a962a9a216c215138a10b44d742158842109410a442d87ee10b2289c81d0a25160e12b867d24bd144e34d82d108423eec7c986c926361b34289845322662aec38a8f230b063f3a2c7c8cd016a13fa2c6c1cd1389131e2138423098d0d669c78359137a0c5452b4587914256022acc9d312f100c692c9303006114d694292e9131914ce28d93c48a571a54553451da3b214e201ac69b006910760b08c1d083a172a288cad51592153c34a84270846109430684f9117e436c473853b1a06172a272c47308ea1b5c005845686cf115c29143598d3a20649e082d10a3a0d9c1ac804a886f206423993330a210d9e2728367086e154c4ce842d1389147634e881927820d64168870106ce10dc28e4367954e0d9c4dc451f90324c7227bc5f109e71ce48d9442d81ce10b2272c3f107e6278a1acc4f30c6620641ac84ef05a21392279c4f705a213cc4c0843712c913ce34e8819278213dc279851d862a26a2279c3590bf61474279881905a2108c295851f1f4514ae168843713e5147e86483a68a3b0b4421b8aae8a33099497b44378aa610da288c785136d141620691d52856014a27cc4210846020c25344f786b213bc27b81ef90321a0c0e9869d05a207bc3c2847309f2168c2c893c923f913e62108423203107be34181d30d3a26dc40a83bd080e41a40f794891b36165227bc69d0bf620649e082db062a298a1acc5fb0c5a18941ac82db13190d6631285fb05a213dc27c843706b2154c55544f985b6) (ReplayFast.packedGroup 6 0x2764537412d800a10743388693084a109c0e6865110d207842fd81f902a2065c096898485f7001420e86710d260bea1abc71508a5001e9f280068453439423d820b80e608120f7c005039a109c2128582828350442b686a5040a07bc2f9412d8756070a067c0ad004d00c640d913e800b00c4002802480371a8c0b1820a800b19bc00289c50aa2001434880cf0036109c21286b11206243c86d88a706ae1ddc30886071396274436f86a1135e36c44da83592b01033e002801b0c3e259204ec0c9019e009a038c205058e01cc058821901f1001600d800525d2001e30f8070800b19bc00d8421084a027421e92e9273e02d40028955119a0eec27f4005887a006c974813f07d205048018a77273e027427781910cde074c00292f1130e0d3454a838507b231344528ac9119e259a002c01b0842001c00286d11e263e3c09685a710fa1f6c3f48f9326fe00047b88a3d0452201c14d8f528283006c21e939f016a4ba41f4809d09de10843dc81411b1e11a46f591bb152911a63378421084e10944a689551132233435484fe887b184400d41418092462204ec09d02810ed6349836b8d2227f2169c611140505060c886110a6a2aea04ed0af278a0504544851b1532181404e8a80828307b41e981410cde17ec213842505a6073c34983f303f222640a8889f280e070a169d3c5016a07b41de90ef0cde0b4c9f2853308d10da6347836a85a707b41de93c505a6246c0648607140e1a940b5820685a7181c55f409d8ab6027210ac65913ed01c6308898c8037085400d8070847f1a842b6840d02c65044105949503df17e4313930280e300c40388add047e2a6420081ef140e1a941b48d8d15aa0b4c3e088e112a6086c99f84bc85971a44376423f85b64ba456a417587de0062038c41d03de1a8420e842302ea01c44f7840110364f0440989fd13c603ec0748f090bbe3be2038c2cb00e2206c33786a103a6109c2128a950ada052c6368a91016a1a4450b9275047e24141da8a8920f6245ca134071884601c2165c42305a623844a9932d076a0b2c348843d00e301c48ea443d90362a42164c40d0faa33b20bac41d05b60b241c2838b072e10f43ea840725a206040ba896a887b4ba453b42c985b60b24348843d1142229483d88cf1bd61acc3dc85550aae2ad45649429154d10f61ec86a12b020c5421e87d514e110f62988a5c885b1f54298441d806200921b5c691159d0d5e21184250d2214e217ac57502f204dc7ec42d98d260daa10ac03113ae08544ce81ef8d2607ba10ac9c50062275c348888700362744206803113ae4f944b28691042a26d421184251206243c86d88a705ea1ddc2a180e11aa20b6217ac6a1210e0b664dd89ae85a30f64ac042158036274421191d502af206c038d1df0bc617b481c401b80e2006c10a89b502ae32144ce4157803608544da8401039e055c01889d70d1e01c4168815102c226bc1d282d90a210b4600d81570062275c34784c6842b006c01889d70d1e0b4420e89af02ae101c1f984270846540c357821502a2240c1c288e7296a0b663e492d085a3006c4ce801b02ae00c44eb840d0d1e109c21182150d5e0e1448188e7296a172c3e4815106ae4b444d74157803600c433789d6803701c4216813f0036055c34784af084210941688a890aaa1aac99e8905144e23241f593ad09fd0b4634784270846221c10a8903120a239c83d94b50fba37aa0abc01b027e12bc0188ac300622a7c1688ad90d0e055c16c876521de291a16cc421084a128ca474157806202d406081f107d6291a00dc13f095e00c421084252b0e02d400d8ac302ae12ec27f4157806242bc21e8ad8803704fcac390af095e0bd4257801b02ae154455a41578d1e109c21282d902ae27da16cd2450ca6108c21282d907fe42040a880e11aae2ad200dc68f0036561a17ac68f016a10842138423084a2aec2aa84ff118e239c44c85cb039e054417a44bb8a962b4a0abc1cf02ad006e2aa8421084a02d400d44af806219bc33c8ac288d3108421289dd097627da21ec8cb11c20b4a216d28500e107be0e781ee883b109c211841c83df1094213866f24e901c60388031132e19bc01889970d1e109c21181ef0f9252d4868890700621abc4cb41ef8b7607bc4bc843d02a20624206842c887b00c44cb868f084e108c23485cb02c210f20f7c031132e1a3c203842d03de0dac4b54469884e1094474888d039e10f68ea896a885b00c44cb868f084e108c21285cb098e23b40e7883512d61a94a0890810eee03842a1898886d7109c21281cf24e901c61b5815500e207bc4ce4359876a2262164c66f042b0f64216407186d60554164868f042a16ec038843d0842109c212866f07b249d421683591b1e36640ca85a31af510f60a891d513dd10b6213842500320ee493a407187ca05540a8807120d21a1c17ac2d9140501c60a8815502b21a3c038924325d2280a11fc421084a19b42aa801b8d5e006c27f4071884610940708071047e2b242a882f50d6501c60a8807300e210b44a38a76885b10842118f830b463e5a1ddc54915910dae1648423084e1a3c2e590d1120e221a164c2150062275c56c836b14121a5c0aa82c911e221cc0fb80e715a50dae01886a5081a04e41f58a4706d20c6c54f436987ca0ffc09c4359806210842118d991b260d646c742d987fe)) (q (ReplayFast.packedGroup 6 0x2d2418a8b310ab20c6c59040ab88d20ed409c831b0a320c742ac8cb118761a4402b890f114e26ec64883d904ca02ac65a455987d6150e159840903aa1a94298878928960f4486287b506e61f5a28cc5190a6b0c5464145198cde0c5418e8ce71896015c482907b291e1d7c20686a50a2104e623482d7076a347409c8519193a14ce15983eb081207541c3944f102214ae0da8f45203d1466348866f03aa0f7402b93b7120a345c83d87fd0f721a943c482651a4231b40a58ee30192509c18c857118c652040134513a5364e9c8ca4139877632741f5840d0d4a04e4668831318c634741dd8c9d081a1a9402b890520f634843e0915b0ebe14461b08de689f7034ca3b44f9816a10c427f44df91ae015a263cf4505ee062a234c2d708d22d24577831516622d6c9ef8057164212f6a0a890488d30b5c1da846909771a9420691d51b1a12bc2988789218a0ddc7a2818a895f49648ea840d0d4a0754a1b80af09470154a154469a3aa054423484a327be0c6c68e44a38cde3274a618cb1072e015c23dc905120e218442c9549021a069a234cbb906362e5216bc025076a346416b44278d222d6a210c5510aaa34aa16bc3b505ae2cc4352866f03aa206c6d8878105a6477c5ad87770f0a2bbc348855127be03a41ef86b104ca2c841398903120a2d745aa90db1b5a1a1429f84df0472088a16bc2d305ad0ce622086412aa50b5e40d91df0f921a946d887850eee0ffc0ea83e10842108c1e5842705824db49618385221e0ea43eb87ad0f6611a46738d8900ae33ac48288611b5a0edc16b829b067233846528641242d11a62348551087911a6002861f27261efc3598903120a241c86d886120f620cc1db8dbb297610f434880e90a7e150427187210ece249c4118313143510f61898c72884f1a946d882f924b1108ea278da288430f845d2936d07520c4c5c143b5804a2ebc2108423076a19bcac18b5b0f1219bc213945901c2187c9e844278cde560c18d8cb0876b2ebc2108423076a327421382b308560384349866f0d62240c482907703f60ecc21e941517710ed65a4869307ba0ed45dc843d8d2609949748d208847306c581843d08c2108c33786b1121e0c744538be11376331c607443d887a306a230c691185110f618d8bf2884f154468e44238aa230a2210c4210cde108c6688425873641dc48180571a39108eac1831519cd108660d83151805107650883bf82060444a6a43bb863653a21dac0bd27c215f49ee8a110bf654d430e8d170a8a09fc6874393861e2c821b5c36b19060c64625436b861e0c4c61d43698c321f043fa932a85db4c8445a868303a61a742838f6f103a482c74f896305da4e6c333426f8d0620a48348045080a09bc054913c86b306dc141434987ce08ac191834885f752fc4ab42db8d0215746ce42d9872e0062169c81b28e904b6337812c84cb4cb48698a2a847f0f84191839d2a95085620582b307a20acc20587891aca431412587b50e7606dc85c41efa0ee055e44f8903129a104444387e91bd504b69bf90d30cb1001e33e885f129a0f6c6dd4005883a08543038005159e001c070823e800f49640964005842a17ec0968007077e107430f840d02ae00143388423084a099434881ef21da1ac4070890f2286229c2ac897c83df10741328691025a10342a493e5000e085420e861f03de2612132c41d042a187c096840d27ca262211fc41d000a108c21282d2800f107410a812d081a001a114c73904510856002841d0ce20734213842524ea04b40ab8005083a19c4348821515220f7c16d8ac904ca29c4ac0838b07de2284452927f04e2334c430907b119e1d7c3dc80b504ae1acc0938545174e2ad42809121089a113c27384e904be08fa169c55121d909969f7812c83df001420e8671039a109c21292750bf607ba10ac369083907e642f8903129a35ac5d386b083df00141ef841d0ce207342138425113207bc42f8903129a049c6b586b121161ffc05a85450f721d7c1c9412d825a10740fc82150c0e281a10ac1f9025a055c4f7841d000a0854169861f13a625ac36f89e6842b04b4002841d0ce207342138425114e27f4348865083f30014096841d0ce20734213842506d649d20abc157000a107433881cd084e10940fc92750d1e1a4410a8de1159d085620e80050ce2109c21281cd03f20ed493a41f982ae04b4002841d0ce207342fd81f91bc20b4c2b6861b13e627f434881ef04ca049c4829377042907e60fc8401025a281c352938d03f204b450384010d4a081c40d846083f3181c20e4157800a107433881cd02ae1a44132890500ad055e0ab841d0c3e26220abc41d000a19c42138425039a49d4348812d13fa10740028671084e10940e692750d221004347868d08462b3c0ab8206825b001420e867105b2107434980050ce207342138425025a0f7c328888f04ca21cc4348957120a078c84587ff0d6202d45d3841b0ebe0bec2a28abb152a31c440d8ac9278244e4531412d800a07342128427083a19c4349888f12ae07e49b8812c83f31074349812703dd04b600283df000a07342128427083a19c4349888f12ae4d4c002841d0ce21a4c2128427039a194443481e3016a17ecaa98265120a1ac42a2888f12ae44846dd8005083a19c43498425084e0734328886903c6099448286b109f60bec544812d07ee) (q (ReplayFast.packedGroup 6 0x15822d2c5510aaa30821afc38f06bd16669ae93af1409162615986a108161e2429887cd0fa216920b4c169004d137e3488549270d12f60398026884b4c4c8e34421836a0c0a1dfc1091f490dae3088cb4855b21849ea4165819a009a0a4c255223d048e3d981230af104de0ea839f04560c8c93289f90ff6528415a8137004d0296052816502920ab44de836b07770ebc89442ad937a0eec156414982ca4d040a4422d87163fb20a4c149137a05920a4c22d02ca20640a4422d82ca1a7c116840d24b250dc1b080af216108b61168c63062a312a116c31d062633420b2c0a523760594210822d09be0c6c5ca8bf308d232e2116c1650842109425e8025063a19bc11683f32b060efcaad8d6b179908b65b88be1045a30a225ecd251772347425e8056884b16246928cd1084a306a2c4c315174a33bc60184698cfa1072210c165014a11a4210858906362fcc65c8cb10b2b19bcac145899a4a327460d8d1d0632318c2a880e70cde102c02b952b1206054483b93f519f20e84124836e884300942c4831d07d611a400f81650cde0acc205878908560384210824b29aa0b741158be086e70dcca1f458988d2007c0528d250b12345a234c3bb055a0594234831519de300c337958319cd11a60b28d2519a2306c1cd90771206349460d86930cde41b4a6386b0842f04fc36e4165814a059410b846909be0c6c18e8b95197230ec6588057121e229c4e988a30b31137e6928c9d17724f7c68e446987ce150a10bc3bb042e0ab664183151939085e1568315063a2e946778c4b0cfa085c67342ad99a22ee41898c631a4a3474116c66f042f285c2348904835b137c1db4165814a05940d6831b0b2a34720d6c0a502ca085c0d683d9197232c43378a17121e229c10b86a5210a560464841ad842e32720b2c0a5077606b418a831d1906059462541ad877602946688c9d0626318c0b2c3eb081a1a9492c91d5169e4214a1b8d8d02ca07a4a4880af045a06b40d582ad055116e631993a08b5b010c0e445aba03a45f22d3c633229516960db824b2171166e4678a168b3334149ef8c90827b0fac09e4595a76e345c48d823c8b1f206c9e044618d261182176d3990ccd091e12382ec8b1b1e2420582b304964ad22c4c589193a4edc68e45898aaa19bc159858918361a4c3588903120a41dc43083b71772074c1f5926519f24fd468e45898cde34743488659120a21841db82171771160e50b886b27e9156633786b10a6b434c9bf414981f60524768452b87c64db228cc86120e911a61158dac8293052460180e9185110f6867916b27d510ee1ee826482231a4c41c839a814b02940558111062a26f4598442f886212aa052c0a5137a02aa052c0ab271e02921c9c7bf0f760d4e3b3892b06a504e61c08874814b02ac09c8110800b00140524211800a0842004c00500110e06002882086a7001446d42ed800a1b52139c00511e9091e002882a827304e418d8534827304e4123831519c1091e33e81db07b24f5405f886510d223344ac831519ce4df4996875f21160c7467587b908d2312a09cc139062a091c1ec8c0319ce50641cb842e82730c5409c8ba484df11242da424787e60fc46014111815626f40888b4901562cc412382db160603941fc82ed15de157440f899b16b603eca0c886d10c24b041398b20848f2cc41768aef16aa091c58183ff08760e4a123c3df07f2514c5ad4111822209bc123938f015509ce77f83e30ee64db43d591b502263822123c0ab070226f41238ce104e630941a98d6b10be41dc89c8d2a86a702f465583e326da0ea41898c6e84e7207c1ff9355061e32aa123c353076e2194466884b10be436c83b80bf103e0f7c33e85070eee091c0a4851904e6339c21e830f20e20f8c65842738d3209ca21ec43d19cd091e6018c2901d2152c2708313022a14f427f8be100fa020c22e8431048e307a1a9c0bf103e0ffc9aa80db07fe207c9aa90410a0e3dbc0298ca104524634a158e6f1cda399c1a983710a96154c8d283991cd114660a485190d32339c68283f926951466867913b1989135634c80e704e50e060558381137a0b6c5b88bcd01ce157440f8ba501f644e477f886d10de153c34e8f6f133641ec4198bbf0f9217ec02e8bcf0f824cb43f783d3070a4db21c0c0ab178e0e045b88507137a1ddc5d2814909aa2f321c0c81f07fe4d545e693b7172909be08880ab17720e0413783b710be41dc28c89bd19a1146660d91391a390e061c08bb88a0b10240ea877307ce0acc1c392b5289e0344295446987ce4b94115814d230d0e064de83a719a208a468e826f01d219f41db80bf0a961384432884b119a0c4c08a84ff18c601f404184311a1e091e2af8de8822302ac1768110829303940738ce6822302ac4de80ab0292091c60d8cd101f6347489c886d20f603942ae869d10323bfc2a78d0f00ba348433a87c12aca327406981111cb1052605589bd048e02ac60d8cd101ca345c0a480fb1a3a152c40c8efe8293345c668830f193a306c07285450abe343c07d8d1d010644e434c84e108d221c41898149106a1a7440c8c630a7e38246b083810132093c43f44699a1e345c690861708660b5c1dad2f5226643fa16bcf930d863e1a123c0ab137a02ac1238cd1048e04e41878c9c84df4e3c68b413987d609bc28240ab804a0b5c1da84690156) (ReplayFast.packedGroup 6 0x192c51546c588221654338841d1142229483d88cf142e18066b68c268823165433883e7011a1a9c0ea8411142e24144309549016a1b141598409289e14141c390b90b9e1dac560868b046e1802362c59507ae19c42088a17121e229c48288612a9202d418a864727de379c18e9581187d10460ea83e7011a104415984090a0a1b52208c59507ae4fbc3628411114241ec6b686c7862a3392208c411062a0e2c66046c587de0fc4660459587ce023436286d10d8e1dcc36f82b305be08ac18e859516c11b7e3379583062a2d92363c6d10d8a0234282866f0d8d1b46362808d178a285cac1890520f61b446b68b6e8da302341f381d50da21b7615984090dab0e1ca2781b5060e1b4e32394508da31b140468bc50d8f285c482907b062a524c3e08ba28d8b0234362890520f635b45e546c5811a1b145e58d6f16d91b16362808d0a0a0c545d046c5811a1b142aa8bc28d8b023435986bb8c222f2a1aec35d04bd134e34884e10a9214ea128c671039a1a4405f84e104a2134c47d42fba656184417d46b58eee4542354d4291b5e521a216c6a1085919de3a9871f0dce336c3be46578ce219ac5db465189063e8a2fcc0e5199917d627b92588a4b0f1ca1b40d1889e034429245db8bb60b8227bc16f0d4613dc8d745d78bc647522e2c74d0f49144e22484d888e311c428984831469144e7cc849d1c2d11c67c18f89092238520ebc1d725c50b96550804304e902ce05980cb004d0b3e1d6929c859341dc1ec815685370e2ca98428b8566479a12dc3eb20d1085e34994d283fb03940738ce4827b1d6c04bc0b109d902369748097099e0fac55485890cde023409e81878b9217d47de81e6812f0234a62866f030e025ca6f41878a66184430f8315165d060e3088cce812f560c2f5408d87d6025c04681830b1241b40fe866f030e240c482907720f6085c18a808e842f0e6cac18d6d19c907f633781871206241483b907b070a0fac09f84cf03ce30645ea87c10ff208ac3af89f905bd079e1cd8ccd27ea32ea0c1c08d012e0fac2c481e7070a060c28941e7a0da19bc35086a70b76172c0c3890320ee079c0fe90870faa1e643ca80010fc23e9a0c1c4070faa0fac0e98c0524ca4b4415a818302f6009a0fec1fd07362bec1c88c0683fb2c9c1c88cba83cf3eec7d78643099612fc26684b508fa3f0c7c98e211f461be41458721244e3512047cd6d1801023604b83eb011e1624046813d827e19bc1f5813d04560eb410b89f9068e46f438782de830f1acc3578a170aaa05963498c20827b0c7418a94dd2b06311a046c09707d61a9c836808f0b1203ec95985cb0d66241c419813d011a3dd42b0862f1dc20d4408181651d1d0236959813f07d61f243e687d128721fbc3f981b707961ee439f93c703fa08e4978825f0f021d7427592510f4a1584317808d08e2136209ec6a720da0fac2c480fb25661a840f3813d273e424406381650caa05a42fc818708e21584a8c41e7a0da172c3598907106604fc0e987c90f9a1f443f781b70f72079c403939f05364cc20f3c5cb0d4e1712047c09703a6023c0b1c6a1210e1f5489f840705ee03ec3cc95192292058c7ba810b1d7d058e191839f059d023e12d80970d4e41b435083eb05ca1acc483890f0b1220cc45380fb0592023c1d8816303ce205c1f683d90821096e04b86a720da19bc1f585cb0d662414483907b1066162407d82c904b61a8484381e7227d096e16483eb011e096a164cf771eea3afc32184cd020e384a12dc0010d420ec4115816303ce205c1e382df0ebe1e7c3cd8fa70fb21fe20f3c7990f2a1e447d48fa51d8a54647d386f50c8645b423e95891ecd058e11586a11f5e3cf44098793078e41ba047c6a10f921f343e887ef0fe606dc3dc873f0dee023c1d8825b1eee3afc7b0864308fa5622047c1d30456379c972906f018e079c15b84ed0442088c333871b0bae44cc0479152812f025c0b182c91552144e1cb838b167a2cec288c3d907071a4413243098f7209c20b1c40d0d420fac84387d51aa204dc0c080cda17a0e0a04bc6470a660bd420686a107d6025ca0887810f0a0d8417182e1056a08e411b812102c62a6c00d85730611025e29980970c8e1034350880306c20332172c5510aaa34a467f8db516a103363e887cd07d6074c405825f1aba0adc17240978c8e14cc17a8aa9081a1a840e980df23be44fc3c0825f20da202c06692ef012e059433388570bae40241d8874d0a250b26554840d0d4219441c282c90a66191c32b8b35071e144458446578a660e441cc8511189d194683685cb0d66241c419890321b62aa42998651168a2d0c5a38b270d2203a43e0915123b21fba328d06d0b9614cc359890710b21034350836107d647540a8938b0349191e206876b0ee2097c0088791282118ee3c0875c8c2f0e4462746158caa4ae21c1c323070502ce0598026803f007c07d458b8f82162a0d4ce3d0b3a06a480940cd818e0332147c409051d183e226957681672a6c059460d8aae15442aa8d26819b03340b146018d4603c430082188c0715cc3db46018aea4c422ffc6e909da1ec22fbc61119c905a60b9816882cb031c0b245f58c22346a2f5c61f0c222d622f0c06d261917762aa8b508b9f0acc16e41798d461024840820702f208622e5c5510aaa344a2e4c611183117167dd8faf0c5e)))) (q (q (ReplayFast.packedGroup 6 0x243bc80ed0b09191e89b8b8a8c871a8c8438d510eee190a190c30f193504be5a18b450d22156400b8b188233422c0618119025e1eec429832089bf35b486984de8c8703842c2463b87d2051c0f4460d889201422fcc31b194d174e58c830f164d0a562e985951626464c07d80e1052a19bc2fc860d142e1a444818905120e436c43088c920f620cc31d91510eee50443e493ff16320edc1c886652a7a31b464d463b8cde325c9ef956517661f046368d148c1f31e40608cca8c1b136c66645f9990e0c3c65d45d38ba615442e585550be30c5466e45d38b2a0a542758595052a19bc2e9879902220c3c26d94e51632321c50b80e9040a50441c8861f120605443e485e31e0a224417783628baf0e2c59245d38b2a0a5433784eb02220c3c26d94e5192e285c074949112063b5c86d82ef0b090a56a5c831b062a31dc3378c7f072e187c1f783d9052913ae6668c79057a332a26dc30f19310af63488558855313ac15e4235846a1c6c02182a483030a8c15480410131031615980c4828306043ea814086b303741ac83ce86570cac04a874f21c2136a195c0950e9e0caa28cd07b0a31170602085c08b8b401482445c1807e27e44044595a67e005a28cd3530a3116268898dd705bd00463c080108b0b1a449a345378e9a0482008c401002113a634984e88a1f38fc089810b1c1113a61cd913b197d0cae1d782a8818b094c19580c507a1137606e8d7906b31d7c6e7432b865609541ac445b81d22f721facf6904da3dda1a3cae126562c3a167c70719f50ade2a8855718cd0a3e2b68259044a026212cc043007e16c2112c06900da4d320f3cd6b15c9075e8c685f08333010c22d41878332382a0c2c3ff0d4607541038225016217620bdcac51f6e16147c341018456522c85840d1a03a50b2046c0e501d22bfa02fc4e101de358200bc01700be03443b981010b1a0232080c0d10a0a1a8c3b9801707ce075c92c840d002208e46c686ce81a3005c02f859508220232059c6511f85023607d807188863b4200bc08d002e0e1c350853102f60acc1f385890da610aa00ec6a302de0a3a00bc01d002e0514314856d00be133c03880fb088602cc9bb82cf0b9609642568ebd0f421e647648ecd05de5472059c6a7003a005c038805f04a212b40808560802f19bc00e84cf00be034400b862f030e18bc3b99259016606140bd4017803a133c02f808d07ea0944359890320ee079c00b8b6905f63062128c5510aae342a068c08d0cde0074267805f01a218bc00b8187830e111a068c05f0b961a9c2b084ad011a005e1a38016803b094400e810101a10076128808d0d4e017c2e586a1002e03ec22184ad0f421e642b08ec9210e189c00e8447056e0ec48934251811a017c12885511a362ed46c48b4484a31a9c02f94c504a21374321855b068e12b226ec05f068e111e07d84431d8d094602f94c5011a172c3598903120a41dc43088c904a20e6c00b844684a333346678b9b04a2332a25cc5d311ae3732256c0fb08863b12223cc1916d22bec2e08c148887110c2fc8c168887039c0748bf888231a849e043c987ce08ac1cf8de7196604ea1aec5d723bd0d460a29486868f1a843b983e728610ade3e887cd036e0f9c115874f05be111c15b825e81971f0c0db40b382de18549e987730ab60d4429380cb25660f9c8a180b3078e42920ebc2b70ed106162ad83e70472110c3a586cf10ae1372065c0cb01f104ee1f392f280e70e5400c405f87ce0d1c02f80730b120d1c02f807301f60344342856d0d4204046d48ed10cce14340818e7c82031a843b986850ada0f9c3d087990202205c0bd82390f8a327a080c3c7079242a417140d180e61a9c07d80d11f5e042c76840d18ee6034408086270c5204ec2f185df10061f540bd92530b8a02cc04f93af00f504ee350951901324b1c03693f682031a842b6816302f60414059810102764dda0bdc80306b9058e3e2860e820b15b42f78077238d0406342856d01664acc09d81d70132439c287810080e71a142b681d50d46141433384e9145d017e1f385950b1202342ca81050d4e0d1c33780fb00be189c31485611b2e01cc04683e7064649940b182b5070a546c8a4405f811a165402f866f0faa01ce18a807308d21042039cbf717fa2d941f7822c80bf165407d808d068e15b4350805f0bde01cc25c801d25fd01ce0468595020a01cc7d741058aa215546108469178500762b686a10bde471c03b879f0f3212e42569087102e043c1e3906f046e035c00e8185028a539c8444073868e15b435085ef238e01dc046859500be03ec1f38d9700e6421c932817b0f2a2a6c97d914880e701dc03982cf062a0c74a6e846916ed01ce8dc8185003a035c8a4405f8d4203ec2dd86a70ac218340398ec50c761f343e88803036e3eac7d487530c8e3e54392805f0a6e0412323d10926264074080463b9f4a15b400091c70bde4b5c3ef8fa68b2b0f9c04681d50dba023400b40738d4e15843068fae802f1a8c1f39259081a191c00b8b132306363454d82e280e318a42b691af02de0b1c39c92b307ce496432387cd162601cc3678a9b00e208e431d8120883b501404a93128823560c5d0434787ce10442c484110b2a19c420e83d707ce1b1418a8c012b020c745fb8bd306460e7c11591c5068e1ee4093906710c621844708905249a) (ReplayFast.packedGroup 6 0xe443518c970c3e074c33783dd0a621f242e590f50d66345448282f50ada1a1c636814b20f625840fa87fd015a009c3dc80490b6d1c361ee932d25d2345236fc53904e6305429c82730c3e1504321c66f2ae233ca0cec19d04e6190c2ca831b171d190e1398595033a006432193ef09d70c6c27546438b2a2fb49ef8c20833b14e42ca8273192e2ecc9ef8d1280330f5c338869307e6067435780190dbe540a275cca719161a441f786d0871b02041c681a685a32c6c9ee8aea84e715542ca8273001213ac1e782d10d222d1418d8b1c84e7155413944df9722274c646427384e61a8c004842d0a621f24321831b03aa187c1cb86b3120a241c48788611066229c9ea87ef0f7226ec2ca8c8d1712137c647856d0d0e31b40a5870c8c87190c35185310f9210b41e78595190e187c1c886b3120a241c4308833076e19945c592e919351c364b080ad01b2012486f44eba7de09ce13984eb0a722bec2ca831b15e913ae004869304e60f3c21685950aaa0b4633686b109d6243c453855905a22c5a383c5550ab11c0e1d48bf486db1e1ca1a42738b2a00241b685390aaa10b41398643818215aa139cbe917ce0fbc139436d8b2a19b434985550d62243c4538539001210b41b686428df315645e846e7880645d232cc55917cd163e32386ae83474dfc5c4419d87ae068c32c8dd510be06747aa41a3a0ce0f5c32c81a31ba9150621680088a7f4cf45f441f987be19b40fc453980120f3e350858e86a702d41e74185a5d2308a004c66f030a16541a98c7d165600240188cdd197e187c9ef9571173e0b4c5fe43538cde16540c28353061e2c6a1a9c009030a14e437c82d30c3e0d4a271c69108750d4e00481850a721be435183ff0b2a1b9c0748551142e240c482890721b641ec419830f0d2228c45c7881b1b620044018956f1b76204c3bb86f319161eec3e485410a7e0e44a5d872109c60d4a37cc595061e2fb229cc18500121be42a885388dcf1a8c1ff8b510c3e1b9a29ccb510c3e206cab885388df31a4c1fc82170d6203bc4818b5120ee206c89d8538830b15540c246e790361b9c409456b8cda15aa2fec61f0c222c7a15ec61f15c506160048595030a0af440d913f0bfa187c29a86b28bfb19b463f8c770d2217f430f9571120a2f9443082d3076e2e1a35ace7d0c4f0304a96418580120614169859507f61a442fe890321b61a846d8849381d21ad21fdc66d02220c3c5f741858df21a8c2ca80090926038458983fb030a206c7dd418589261a9c313868b03090fee38186910bfa36c4481877707f51c0e30f830f16391be62ca80db001203ec40d8e7d1da203a437646278d4e189c2b086f887f7436c1fd46fb8cda4dfc646957116391be640d8fae8de31dc440542f185e20bbc76b46ef8f8a0534a3545ef8c3e186c59441d783ae17ba376c0bf01822e42375c6910bf91b9ea7b8fba8dcb184459746df832a270209bc3e7026d019e03391c0823b1c4c08e4053881a014a32cc6710ddd17f633686588b0b1a3c2fe4011903600421fdc5490b090cce19f8332850f0f2c14342c587f60b12335c59501490f8e20189c2879f430415983fd079e0f8ca2d45fd8cd617f236ec3f31b6d0846393821085930e446a042478ce21ab205dc3f107e62ff2004c247001202ec1648cdd16a230841f886930da10b26123800901761a4436e83f30da20fcc3488b2b059244e236ecafd17fa194633783f10ca11b5630f83970da70fcc301c66f02830f6400c4009848e002430180bb028217c2368c3d90cde0b620a0c6910d9e0ecc1f883ef197e09940a08cde8d9f19bc348865187b20b6630f82d88c0715445a842478aaa0022061d37f163102ee2e58008802f35ac6dd80c301761d843b182468013005c00486510c060fcc13946038d2619bc358890f114e241483d8b2b07b215643fe8b150f7254c41c283d92b020e5459292a3160914e689f8cfe8013005c0048539062a2ff229cc0170012194457b83d90cda1a8430f812f0d660fbc481890517ee436c83d913f210e1f54047937f0ffa1e543bb87850f021e445ff856d06462f943dc869109c2180c29c812108ba08e438d85ef0b464cc2362c69117fd194618a8017801219446658bf90d26156400b8c788ca319bc00485950222532a321c6930cde1ac448190770c86241483d84eb2276192e9bf8c868c872d0c89d8cf28a330f9c6d686430a31191e3488693182d190e11583b08ad715649bf87650c9a4c3a275cb430ab22c6214ac66d0cd62d4a004c295001213ac3378b2b19ba1a443588905121e41ec45389bb197e0504a884295802e002427582bd052a0c6c63f42958cda1a4432c8903121e436c45386430ab20a5215ecb15057a2cb2275c3150011136e9bf8b86852b26ec63b427387b204be30f8397128903b64dd8b9880130024689828d0d66241483d937f002e3262004c0090cde1a4407686b1120a41ec00b8273192e267c68a40ed801204bc00b80ed04e70754351856d0d0e199c0a08c6d25de0a5406f40ed8cde1a44a6286ad1206436c321866f298a1ab448388330ab2321c64d83910cca1f2414a91de801304bc2dd859509d6136c348800917664f7464b40098c3e1384348866f0d5a240c48290db10c241ec32381cd07be377c5c281e303c2288c06180bb02521ffc93a87fd0ec21d8c3dd856b04e6)) (q (ReplayFast.packedGroup 6 0x41944dd8c08850705946048c230f960e4469688ef0cc90a06304957101da2f6c1418906830b302433793cf01ce33fa0b2c15902aa3022062c643182902ee0c280bb02ca4ba43378009014a03b4482907b07d2428400b82812a22031415c82df063a0c6c61b4281830a002404080a4830b02ec0b2866f0012061405280ed120a41ec00b870d192e14cc09b8ccb0626317213bc66f291d06160b280bb03a649641f28323073a0b1405786e7164618ea0b2c2770176005c0b28281182a0f6413281848503005c0b2800904ee02ec14092e90cde3f1c1d983f304ca3452140c6d51a2d09de1ce80bb03a60fa4932801700121a9c40d907117ea0a1c08d866f0c3e18f4804839917b60674622423f8aa20a0205dc017001208fc05280bb176619bc076890320ee557c5b5890710662164304868f072e1b441f88277173d02ee05d866f0012005c11f80a501da241c4198859120a41ec43086090d1e0f7c6dd80cd05ce0e5c16c83f107b609dc63e42e7819a218400b92c1192d033619180cd07ce0b9a05dc66f001208fc052801701da241483d8861120641dc1ef8d6b1b7602d43af80bb256a0c1c1668bec860f557c84b8d12817703b448190770d1e0c1c60a80bb05b10c1eaaf819d199508fe3378017001208fc076890506460e741f08307103641c42958b7f06322e3a183c3e11ba108fe3378bc71a56187c348823f0d5d0b9605e8c8a855b05640aa8c06818b10141f581d505660312141c859071903b63478f9c80ab0e7c1b740178cda002400b80a50d1e182429a86ae802f03b402a80170cda0024a618283014a1a3c3578905121e229c156907b11921a3c33683d904ca37ac4dd86d1191e1ee464683b902960fa4270854909f22232156c68f01020f64132828b07d24ba485082b9063a0b7c61c428ba5d23202141c66d05061a3c3578903120a41dc464907b2abe1b445f783e907660ee41328deb09c215245f887b9111a052c27c428397e6118436a40ed81da046c00b80810506002402a83eb0a8619b430480170d1e1abc48788a707b209944dd92e919850a0e004801700aa046c076808107d6150c00b868f00aa0f64132813725d2068e18e8c4881db046c00b866d00aa0024304868f0d5e240c83b955f120a41ec1f581d301020a2c974808e81031a3c328405580aa005c1ec866d001203b4052868f0c121abc4828907121e41ec42c8833114e0e240408283072e136c0d182778d4a14c43e482290fde52ec92c91d50e7e1bdc078815106ee0dc410f81a71ec20b9413b4283802e002405286090cda1a3c35782ad120903b602a80170cda0024076868f0c121abc481890520ee218483d955f27aa1c72076c71b08c215242ac86d517e5015602a840b0f120acc183866d0012005c052868f0c121abc482907b291e1d7ca2840558cda002400b80a50d1e1824357890520f6523c3af8deb0f720a0c0ea890f114e02041b980ed00aa35b406682b517464cc4170814d01ad0dce336868f0c121abc482840f1b5a033428c40818cda0202141c66d0d1e1824357890320ee557c482886101024f545b2408187b2150200bc01706e6111c00480a50c3e1554359890520f64ba49bf8282802f002422380a506e6005c040444781021a941b9840d03aa0024961881b1a3236c43c2878123be0f8421182bf85f20afca15820487f71a94206944486e7020400484ba84e70ad4251408186e60204336811b0c12155434786ad120a41ec48190770a7e425c13943ed888647ca1b9c0810236002433686090aaa1a3c356890510c2240c83b83ed076e2da40e983eb07f60a2e159840b0f120a2c862824b06e604cc329853087f71a9c304844725d218f21f6cfc723e60fb4070844305662aca08dc0090149020699f8009014a19b430485550d1e1ab44819077103611941f2890710b202043c48bf502364b0c1d48659071a1be208dc66d0c12155434786ad120a41ec481907723e6425c07089490df502063538009014a19b430485550d1e1ab4481907708ca241c42c90db01f6119c29c83fb01d2138477f915109a6046c6bb8f0924ea15843bc863d099612fc2b285c30102052c7858ef124063ac2233c66d0c12155434786ad120641dc9d191f30ab228e2232c0db0d6a39f484b86ec810302046aa4129876635a200bc66d0d1e1824357890520f64dfc336868f0c121abc482907b10c2240c47390db14462e2c0e68dbb04ae35ac6e984f5025249d413985670e42005c28e85d0802f119c23280168e4305442e1820501c2134a38fcc1d190d1c769bf8b628e3732c42be8bcc89f3158c27c470f86b20bda173d07b10c22cfa066c22b07ce428415a8407064607541738239046e080410f9411019a0812373c21f23a91b7e39984228c1f0ae437344f98d0e07c427c85b68a831a3c1f882d8855f0f2c1e0834a814f0abc07180a685bf0c8c1cf9197043e372a141c4f1193506de2aa860f018f15ac63c40c5818a448c3b881b7036a2f22062c2b3080a0fac0e990b905be031c06283d1060203cc141438d82b20e3229cc55917c9077e0ac87cb0b990406115810103be0d32139d37f193106761fc8fc6801309cc29c819d1686165458d83d5001210b459c9581114a233c02b8b5082cb1a440b244eb8636322a0cec2730b2a06742a084ea833b14e41398009033a165436f842d19e6) (q (ReplayFast.packedGroup 6 0x93c07c4321819a09cc352840d06c22aa4352840d295a0c8405285850c0e129a1c9c7530ef20e4a253c3df0ce20514347830f19321abc2a881ad120a2424ab78c9710c241ec46187b903c636eca41810d0ebe3254280845f0862129a2c2c6a5081a52b4a9e43218ace0f7c1908383182232622b4c74b2469149e342886120f6095c6b5908b1b76049c05a87b90ebe149c19cc6610671159e5da8b8b09c62eda2acc56503bd1526119951684e714fc13943398d0a0ce42db454190c21a141ef828303ca190229fc81b106110568ef80df0f02097c1f086a5081a075419bc337082914f650b85ea866f1a1461e856d0f8a11346e183370b6d14e65e593e1195d09ce06686a5081a075492c91d506c20feca1b8b130a7214f42ca82728a7b496405891d503aa14f4a15926507a614f405286070d4e1544359866f120a41ec3ff875f0a7e150403f85d28a830d0c320934f0afd14fe05286070d66241483d86a70c7a14d47d28e7100fe156c086934f1c3514f6348840d0d4a36340ea8009187a086ca6286570d5e241483d8535061e54f46c48c9a8a734964058840d0d4a36348ea81d5168a0a3403f821b176a362468d8c3d014a09cc34793e1193114d65a3899f163114765da854d176114667e98b8c89f3192c67944f58f822e02274cb5126fe2c7225dc55509e1128e3e0858483cb1a141a18441194a19840f285b688f74cb458f4473a0f621841ef8d6b04ae1ffc05a81270ebe38ea232c38b08c911b630f86071661034e482886120f6034a233d4870bdd109e30f860715dd0f6e30f8aec851717ec5a6827f021105de3478426826f05dc92940d387b609da066c315051619ac3478607081a1a9406694ad07b209944438905121e41ec4538277063a56043af813700fe4b6c0698de718910336145866b0c0e1a3c1f3859507b209944438905121e41ec4538deb063a56043dc84af019a2e8c9a28b98819b41ec6f587b904ee1d7c430866f019a419caa48c3f024e02d4489428b88ce0f6418d8c7f0d2209941454467881e54f4233866f07b20c6c63f855100ae0bec48289091902218483d88c3028a35a4aa482771bd60c7463e80b50ebe1ee46178501290610c463d810d058e186c253845f0149119e20791d502a254f4337831b18fe2c5402b83970c3e11ea09bcb05026e2c92232c7cb1ef5111e9dc80a4883b181c05242c78ada18a40b782c7083a46ba21cc5c71f450d961b28bca880b1a9c5a686411f750f262a88c7e87734a149b2939e8713049c15843818c3a3f2a13acf791ec209d472b8f7286ff100c3c4846d06f70e8c18142c58cea0b121b9c00f0016063a0cdcf191e1a066c705436f809a115a1b1c16522110d4e3059322865f054c1c88612865306fc2f181c8860f0c8c19742f1826a050c01342e7811a2cb40738af683cb049c0f242dd87be0f7457142d98aca162a162c56506510a4611b802680f326f403c40bb86464deca49405f80be4cfc05d4279903e2692122c699058907fe8b590ce8177017c01289bd01762c6c1878b2a83d72cb49fa8b2481774e4440f824480bf00944de805f16560c545a1405f804a07ac05d805f15f62d142a58b2701d2138433c881900f2037c5748777017e0edc1ef885f10ca21a418990db109623344ac8b090a7a045427f81ff090a2d0202fcb2701ca0fe40e781f30cf2206434e8b4501f613842a5869928323a9c02f886d0eee21844468dab102a0edc2b183bd078e101c57486830cce0a442af8b4110ce09e2148c777164e0b643d387a905e20dec14882dc85b32cd45938b09275e0b62141c3df1e2107fe34e8819050601743af8b470f8220020c6c407031a20540ff87cf0fa61e0429b87aa8177009405d81ea85b3090476b40bb81765302098c777136102ee05d831515ee0f6403c8ae5017e4f546ec88610ebe2284ac083c9164902ee1f980bb062a04c4a6d8fed05932cbc9748ae481770c5440c869d080e44fc40a80a5165a1ddc34b84e10a9602ec3b742c58eee3a9a143c201031907ae01289bd03d50a0e2af90dc834f069c23941eb83d652dc59341eb862a0c3c58c40799032037c8ef840d03aa1a7434184390e02157c1b091d524b207ac2f1813d00f10a06191834e848b031457841a79c5605920c2d557115e38a20b2c73521f60c12098c5d7164d031606080bf15c502ee07393388173045c00240a78f720dfa03fc6a7001202ac00b80bb02ca061406286090cde03b44838859071a243c45389bb150a20cc48188e7112205640ed868f0f960e4405c82c90f8217342e894bb06c6069c68a864f0ad20164391807f18da04c405a884d01fa0e040538244818b0fa4304868f19e6221c481890f20ee229c0628315197e33cc2a184ea830b005c0b286a7001202ac05d866f01da240c4828907121e41dc430907b10b2229c062925923aa50ac44b801301ae0614304868f13762ecc1c693e11b76422c62e8c970ebe1ee448941858cde33cc5d5948f1bd60c746b5875f0f72314c48982e482cb00240b286a503aa0f84200881b1a3236c43c291df07f6108a0b2c6a7001202ac05d80170502059433786090d1e55c4974828282cb059430481848503005c05d86a7001202ac0b281890c121a3c33780ed1206241483b8861050e0a041d483911e710a1e5d58c0927c235ac27483531915031630480c502ca) (ReplayFast.packedGroup 6 0xd44a9d40b9a15e0f843378903120a41dc83d95650f724d145cc93f51741023e349808f1902184413283b324da31fa047c69307ba09943838cdf250a093c5d1401f836e1b141ee8265180242bc5b293e11a7a15f430d87b917fa520c5fd40198066005c00c801f011e17ec30380b9002e19bc34983d904ca0fcc0ab907720ca07ec063814502a219ac0e183ad2979031e1ec819117462984675805b099e21842c38cc28173361433795830bed023e1ec869307e6055c83b906502a207ec132866f039e005c0c886af0c0624141c2838b072a218483d821300b637ac13b87b90ebe023c15f8b9916ee0514a3f8323080e4dac09d823306fa0f0426d82010ed22e7a047c3e9027e4dac6c28cc2803f005c04786070c36060c00f8cc906a2332c05c8b9b0afa19ac63c40b998da19ac05a8555018d023e019801700321a4c33786af1206241483b886120f6023c5cd908b26561ee4667827307ce4d14080408f9b0a04fc0668ccf056219ac25d8cca80332fe41ec801901722d9404786070c36300c5fd84cf0d522fdc5fe9581114a233c3758bfe811f023c3628886811f02e45b2866f07b22414047886120f60f9c0f18277059a2f9205cc66f07d204fc3438c6d011e4ee460186290ada146c010c0212aa9023e1ec8905121e41ec4538deb2b021ee49a28bf680330f64600808f04ca256434788a71806560400c405b80b602e40f041018cd630745cc84691975033e17881c881571a4c9f08c83183a31da010c6a10ada0d4495981d30d0e31b49a1859503ea199c22480ce803f181c6684019899e2fda00bc033002e06b40e78693003201fc08d8b2b015619b4357890320ee436c1738b2d03ee0084269401983ce006499f81008033079c0d686a700322c542ca92db003e0ac423684fb0c7a2cbc17383450f823c1a00cc69307ba0994597814b003219bc34986af1206241483b907b2aca1ee44ec81ea83cf06b40f3933f0c3e19bcab8869307c2100440d80fb082e3b441ce8a3927c22e620f3c1ad07c2079c3b9940d26d9079e96188951212212c48190770c3e19bcab8869318ee0f741328cc318da052c05a8693103603ec660855101ce07dc08a81931d6106b657b807f0c3e06b45b286c527c206de99f8be4835b06b45f2866b25b60ac46008247024e128a0d6c3e106322f4c08ec3a926d9034e30f866f01a6221a07cc3d904c903365fc8693036d0066233846c802f00cc07c866b0032005c03f8af7165611a42aa84f10591006601980f90ee619ac055859500323eec202855b0f56134407d850e803300cc07c906d0cd604740668247003211a457240198d1e00640aa823f1741047601986a701f204743b984ef0cd602ac2ca82c10d66240c482907710c206b40f386411f663e943cc87a11f6a19dc7d841e78af61dcc83684ef0582156c2208ca51f0a02d44a781e71eae557c11594dc835b2fe41f68b26823b03e433580ab0d1e1654353863d0cde1abc481890501f641dc83d8ec70886023caaf82e681f306b407c85fb0bde02ac2ad80a5023a1a14220856d285211bc0b187c302be10a207cc0f9046e4ba4359890510c209cc08094e5003254f2139cc7925822e6a11bc23701f303e406642478aa22ffa11bc6b31206539483b8693036e0fcc0fd831b147106de66794b304c906b600b807f2971047630f86e481f30c6c1e440cd8aa23332055c5bb08d9015ea6f9583298900ce01980cd00ae32145b98b9b0156332c2aa80f90cd61a3c303824708d6241207cc1b7199502ae642928517360f7c33880ab18f219ac3478607277209944828909199e218483d88c3028a35ac8458dbb016a1ee43af9483122633341288cc91882021422f84a881574f7c6664017964e005c6654057806603e43528db10f0a206c8ef82d3081a075435383e101562cb457286910aa219bc1ef859f0202015c59785950a564e544828423073a443c4308dad07961f5c6b48237023a1ecc2a08b2a81571a9c169807f07c21a946d887851036477c20681d5035a02ac21182730ee614ac9ca839d221e1f5c3d9860900fe1a9c33780ed120a241c42c83210a822e641c68b76864319bc076890710b2182434786a70c7a413c82a87f7057e55ec661838d18910afe1328ba284e71a946d887811036192415f41ad90360b4c2ca8415035a3624640824fa7be33920d6cba1170e138c5d140f9806603343378ccd0aa21a44593807f142e241446f861f01f202940d68b9b095e4f7463c41ad8c3e19bc9748ccf04ca0b641c494b281f3165463c94b327c2099407c8b9a82032b9458a93df165903e69748cce81972c4cabf40af84524974a08403381f24cfc06682731552029407c83e70d4a1034a5680af29220404303840d0d4a032c127832101d20c4c338868f0d5e241483d88611206239c86d8c4f035a35ac6dd87cb18ba02d43af8ca518b6117c691803286430c4c62f424f86262dea065c145075a08ac88e813b28fe341c065410187ce02bca4886a5081a52b455480a529e2195c12783130d1e1abc482890710c241ec41983210b0a15443e584a7075a040488e87b90fd916169958cf6894f0bec6304321a656346a127c6570d1e2edc5da85650f82154427886ab176624143b9831311be2dec92683ad024e04ea07cc273190a0c82057c1d506460e840b689cd24ca35f410280af295e))))) (q (q (q (ReplayFast.packedGroup 6 0x1492c80f30436042431e80bb01d61a9429887d323aa43e41b883f506fe15a415b40bb8a8a156c3d086b3034e027c7d889051f2e386c4308289092202ea0a6c6a7002216ec002925901e6086c084863d0a0a1a3c0a680eb0cde1abc35287890a6202bc8ea89031f6a1f247cb815111ce14bc1308538829b03cc10d863d0a0a0ba42ad879f0f421e640d38fb32a163ed4352853123aa357ca2688971266468c22c89291ce248547c3411d9a320012077cc5b1ada31a2076c3b1064a062a075c6a70c7a0efa05dcb0b18b631a462c8b7c811b08c428189f8810f0f2c193842081030bfca1e944280f7093483e403787c21c0a014c077015d004600280a50b2a00240088179005217ec00d85fd0bd64f7c1ed4029800a00240bc86a308124204078820711ee00a400784ef05d21e2429887d10f9a178c2f6815f1f663ed47cb82bb006e1c9412f8d5f08a208ec4998f871eb2435c8889173044e11f41538263013d00de37e86ff1f0e446c7ac401b8ada216a008c40905ea3b8c10c949d0035001600292c3000a10040088007002e00cc40d811101f636e401b839b20ee00c6481897e8023001c0028017006600c4961933f0022206c03d866f01da24142dd818900fe1a9c7a4840502b2156c2938b6680f7044440d85bb031201fc30486a7029619bc076814d120a0f7483d87fd0ffe1ee43af83390686190404f8d1e802301fc33780ed120a237c2dd86a70c7a18241f0881b022201ec191839d1ba214ac804801107ba0e6408c407b81da241446f890311ce16ec353863d00fe182434781891e9a0564606826505b202041ee8127056201ea008c32317e22d8c16c81d30d12049c00892648103182434785652af6077c5b3407b97e215645f3401183e242fc374926a800b00cc00b8007002201ec040808707b219bc2bd81cf07e21a3c3038ecb2772180c9e895030f7224141c28395061a0bac075815b10c2084c4218005063e466c57191c515c1021e04081cf07e21a3c2dd81090cde0f64443860327a224141c28311061a0bac46f907b08f6210ca47949307ce0c7c3af87b90696286409382d9161d0206347860707e219bc4438603120a0e141c58395061a41ec57c8af301762bd203dc017002200cc57d800707f219bc30384c101de2d12008c007002e00cc0408011006319bc0ce40118c1201fc33780ed120a2424430907b118600443b9803118324b6c5b483df211635ac12b87b9016a049c60b81e51bce14046098bd7086215340438f8c80631a3c25c906d16d10046304868f17d2004497493e116d100461ee868f04ca3062003c0a5002246ec0034011811a001c0198017001216543538401103600c435081111b62204c07d8599002201ec3378693219e41dc481853d299d023600391bb000e005c01980fb0b2a00243538401103600c4350881306ea0044088859900f6047201bcaf3011a00dc57c411d823a05361898bd080f70f842b686850f8a11340b1942921be177c23c809f029a01ec6ac8336823b0f74185811997be0e0c5ee411187c20472003c007014903362ca831b17d902e63088cae800f02e400340c7a1c2075a05cc315002d001e00380c70cde02e400b81110232033400b413b976a15f464c411982322eca08dc3df0d261304a8186af11ae016a08cc6930b2a10f464b41119b0a0022063c007002e031c05c41019a2a2ecc1ef8264818f53ac06380cd8aaa0442063d4eb1a2a1844a6740b980661654a72401987be07343368c170c8e138437581f911322414430907b03c604640f04007814a005c00c8007018e133c066866b032219bc08085fb017215b4342814506a216cc3dc811b061a186c651411ba27221b483d9492817319bc1ec83f90d26046c0fd913920ca1aec05c88a10c222184563805a82370f641fc869303dd0406080856d0d0a18a434993d10d5e03bc482830d05062e42080c6930cde4f44357830d01de2414a328cae819b4a14063c3f90d2619ac080856d0d0a4ba433780cd023644e4063411b8bf621b418682830579040633780cd061a17f2066c3f90d264f4407780c7861a1b4458e40b9861a137a003c019002e001c974866b0cde1a142b6857b017206443148351018e033430d8d0a819b0fe40779139042e21b4141851c818f19bc1fc869309821abca8180ef120a2ed4546886107be016a05cc56d017217ec146913910da0a0c30f8ae881730fe434984c10d5e03bc4828bb526163262003c66b0cde0fe4349808f01de44e4260886d20ee5314430907b12064a142b383df2116106c0038c9a811f346c21d8c98803300cc052808f003102ae3088bf0811f1654a6b404f96021b3c61340198cde013c0478b69003215b431486a90d0a0a0c60989050c36163a00cc3df00323062047d285009f2bec0278b691b1230643548c130b2a2fa496088d70701013e9748c190b2a2fa400fc3dd0033191c132401780324cfc01980170032007c34983ab07c219bc04790af009e2e1c1ef80ab0c0e186c0528c7b06a231f42aa93db1ad102ae1ef81450d2619bc3578903120a41dc430907b1ba235a43fe832318fa1ee40558685233d013e00f808f0d2602e406385fb0c0e02942b6814507560f849ee8d3d0a8a1ee49a2947f0b6a485c38c804f213a0cac22b40c78d264f8205cd0af003e1a4c3378707173e02e49dc86af014a) (ReplayFast.packedGroup 6 0x1f5c683807a81a70b1c00e8fe921b21c24964407f8006496407980f105e21a94204908f00fe030e4fc90a68103512c3eb407f8132000c92c80f301e20bc43528409211e030c03f8d07221e034a03fc0c3014a1a3c00192590102004404c87c901e603c417886a50812423c2fd90a705e60abc33787b90d5e2414483890f10c220cc453807e81a70abc85340c3800649640408099081200743e687d1047606d41bd40998d4a14c203fc0570fde4fac5bc838b16f50076959801c80b704940b580270116501200dc1250c52006c00e40598aaa15442fc4057986630c44e98b7480ab0c6418e801f8c22326a008c00300130f841d58412800b02fc1724003800a000c004870f0012000c2ca866b003e0f9c00282b300220624205878926b616342158359013243143b580ed0376085497c873b0f3e0004027cf3f0b8e3e52004c01100060024002401f80060044002807f00131dcc2c64003803e01fc02b801f00fe013c3378009000a05dc3c480110d5e01544818905121e0c8c961907720f6229c0c1805b2a6237ac83293d1070a1ee40a880e1085635fca30952324a6522c02c800280b7030c5a140578c0e00240bb8b55164204b45ad4055801205dc3578903120a41dc83d818309d2061460e805a809f007c004807f000a05dc3c4829500220424357890520f6015402780570a6a4f4407093cb07b209dc23d8765062e2c3202dc00916aa0b2c5904057809e004400f8055001201fc0bb8295021204ba027c01f001201fc084804e80ab002403f8177052a0424357890520f6060a00fc01f00aa4ba402b8b4d0ab60a2c213405780aa007c2fd80050ada058c3c486a1225e1f343e8825f07461da202ac01f002219bc02a80570bd5015600f8109079e001200fc0d30d26015400f8baf25d219bc3578905000a1e242bd815700b60fcc58c930b15d1016e16e86930d5e241443081cf2a06130410980e100b64f2c5748ae3062e2b820abc693003e4ba433786af121e229c4828861120641dc2bd80050302056c60e818b024e06740ab8991023506763c486850d4244bc3e687d102be0aec12f87c5089a437a0c5c2dd04ae5604574415b92ea046c57340d380aa007c0088af50cde2bfc34886af120a4ba49858ade80e751349234055803e19bc02a8005002205dc357890520f6062c027853527a203841f9890f114e1e2406993cb00e64a0ca4e822104a60c12039c66f0d5e241483d83d900e60d1a027c0110cde00140bb86af120a41ec0c586a70c7a0f8408892c326da206c1c28d650f92513433786af120e20cc4819077009e1fcc60e815b1621062e57a90991601015600f866f002200141e7842d00aa1a4c097c6af120a243c83d88a70a6a034e349829b009d015657d8b010a222bfa027cb3d08762c5a00fc61f003e1a4c36a801f112a241483d88df0cde55c45d78005009e4ba4941812700aa1f0416c9565190e10b464e40558d26023c44a890320ee33dc21690971a41013e00f8895120a240c83b866f2ae21a4c5d7800529f210b4027930b1932425c64e404f976a425c5dc401f80222ebc0699283024e4ba43378005003e0f641cb840b009e06b43578265120e2fc46068859062e069402a8118803f00445f4801f1831034e3538011175e19bc002818b033a04bc3c481ad0d5e034c4828b6317de2f9c216852717e6156c32081a7113a2faa0d6c691029a10b460540d3872e19bc00880050d5e034c482831716ce41ec5b0956504ee09241cf87bf0f763d841088f7c825f0e5c1ec866f002200141f7958104e21b44097927f11421ee43468691029a15143af88610f1244bc15d8b6d04be11340ee419d802206565f48b690c8e4f820c5cbaf002200140c583d9009e0654216814d04ca2dbc0698bf0832b2d9c6c48c0c809f36d41f7804e8317191c5b484b91831061e0a889c680ab09240a88054830b2ce49bf8b1683072bf49bf8af483030fcc1fb8b3482f34274a79415b84fa0a247f3835b1c8d055e60e957115dd0536347846081d7102c40187cd01d504de84e85a306990476aab8185115e1ae440240eda20e4872075c3a328f1031602094cc81770f2c1e0802a80b30f2c1e0878a805754dca3e4013832a061a008c00525da00ac03f80110b76075400286a700260bdc92c80f101e6026402c83e925d2510416f82210c7a03ac329820303d21e842b085310452136402480d880b301fc04c868f0b761a9c06d82d1018a39bc3cf87a10ac239d4739847d0dea181c738863d097e12d4266857b1cd639b46f7805905122502009c02b002216ec00280bb0a660fa492c91d501e2225c009821d03d102ee353811d000a00ac03f80110d1e16ec20481d505d2026435287890a6208a492c91d511ee5224a2680f1112e131c276877523260b4415080c50d1639bc73b8e6d1cea02ec3d085610e4a357c1318e7308fa24d437a8920813315442ee402b8056001404c81370d4a14c43e991d504ba0ddc1b886ef06fd02660158685000a141400885bb08121a9c08e86a50a6249648ea88f70542225c05d80f10026198419c910f1a0e093407693770132060419d82a481db1ee434785bb0d4e17ec320855b27761d7c443933b120902ee85383c101d902361e58549074500ae002925901e210240a680bb04920e7c02a821f011a4f8c01540bb829a4b0c35380110b76)) (q (ReplayFast.packedGroup 6 0xc00d80090177306421d8be880af0c8c015817080ab30649958b6880a3422cab28b62808f014497480470d260c7418d80f9187101460238469063a0c6c5ba4047881e0152016c6272a022fb2007c003001e0e841d58385003600b42fd8051027e424494292e9038219a40a8804700ae01fc2e5865e80af1a4c05d4051805a17ec001800f07420eac1c280570d2601440a281c102a202ec00181450382054433780c3019e0fdc32f80810a8a172c128827f1769033e5d493df19e9030e6438583193102ee1ec86dc80a3015c349802d0006003c1d083ab070a19bc028805b80fe0fdc040808e80a319bc34985fb07b254c436e88a102a221840e0812720ce560c35d40478b920c6c055402d80a2000c00783a10036016c0a286290ada07040b9840b0d421e24298802d0fa2011a02dc0570006003c1d083ab070a016a02bc00300ae003a04cc5550ad50146001800f07560e841c2801b083a0294347805125d2534404c866f0d5e240c83b8c1d29f1026634786d281031544073821680ff184467b405b8cde1a4c3578903120a41dc83d805b00f7023c03ad26d27ea0ecc9968cf680b71a4c1f9814080af0eac02ac01b29a1014605286070cde1a3ca6886af1206241483b907b183a1b4c67b899f190d011ea3c8a49060900ae1918a7f003a0bc2007c02b0006003c0e481c700361e2409a840b008e0bc40c782b90d4251e4181873b0a61011e03794668057003c00181c9064629fc178801d07a6076420582b90666133c05281c702a2422400d842b01c200ac303827a805719bc08c8607279d00760ec860e801f000c01581af00a246ec3c4840b003600741b980470c6a0154412800f29324ab43a889f92521003e007847101d9011e00d802b000606bc028801d06e6102c3c491bb0bf61a9c31c80470e8e4ab44fc947880a31a841948530808f19bc0a8814d001e1abc481890520ee41ec023400f9eb60bcc03a818f23da003c95b401d800600ac0d7840b0bf6006c00e863500aa0144a4c924702921d42028c3230816000c26793a5029a46ec0a884710cde1abc481907700a23d6c1798c7504aa43e4298917f0cb6194c2db83410e2e34ca02ac5a1026d01465ec906518b5007600d8003099e05340158307237606bc0a887890bf61a9c31c866f0d5e240c482907710c241ec023801d2932132c262874706fe43e429888510ca619743cd852101b653d200ec003060e133c00d8f5b05e631d484e90e309ae156c06d801d06824994892810e803b000c26780a5060e46ec00d801d07a601fa023d4a907b2419408c402b800606fc09f81450cde050c8dd8789081617ec00d805100561ee41a294e128f20ae406a8055237e3d6c15b80470d650156a7087b90cde17ec317814d0d5e011c7ad82690996510c8a44047921e229c482907b2aca015a015c5fb00aa000c09f8143028a46ec3c4840b0d4e011c31c86a1082214c486487d101ea51e407585290056426c15c87190f4a035423885450d66241483d80ef05e6510c08740478f12102c02380bb0e8e51e2023c003027e19bc2fd801b081618bc0a686af121e229c482907b028646ec3c4804729163d6c125805707ba389c3ff40478cde17ec357890520f61e2420582e928f642749ce86f30dae1e94a3c855b096a036c08780e1224a011c5ea827480ab000c09f81450cde049c3c4840b07a60f0419f830328f21cec39885311eb61a34357890510c241ec0f084f50ff9014600181bf027e0514337812723761e2420585fb00361a9c19184cf13e229fc8d0814d0c720bc435781d905724fcc48294a704960384430907b07a607842b394f527a2156c38e8b6a808f13049e883f709f100763c4840b20060d34157842b28f2527c95b401ba4b2000c00d88570d4a1024a5180f105e2011c9f7801d0122010406140478036215c00180f105e2026401786a50812528c02388a3012251340b5821900b615dc86c87d7055e512a023c01b10ae000c07882f101321a9420494a3008e51341ad834d13f21ebc0404047a8d2000a017c1b323a9006e001807b01a6006c1f4939f03da2aa409f8099047a0724a268047075a4364096401ba4b2000c06783ad0022026403d80d3081203c4079945d05e201440928219005e015400d856d01b6183427b40558d4a513411480551a0e491c887826e80ab029408485130d4e0adc0768605023a54342278560805f0cec017405181e6000c07882f1019e0eb404c807b01a6040400e87cd0fa204bc02887090259014606780030202007400880990f9a1f4409780f301e20bc41d6945d00f6034c028910902ae0154711415781da04743e892ed214e03ac38a94f280a302643e892ed088a036c028844b01d504be20481d5066a0cb411d8d3282034bb4079800301e20bc406783ad013201ec069944d21b2040492387a127da05e485341018132000c03d80d3289a436406780f301e20bc41d68101025b53cc85341098c0e388a080c0110132000c03d80cf04520eb484e811d09b203b4080831d04a1040618e8d0d05f62ec2076cc5b063630d2067c00300f6496407880f3019d034e191816d074229fc10281c901e20bc203dc6a50812000c92c908f00f60fa40f68aa9210a0ee4a7d809880f7000ca34807a80ff1a3c18e85671ad2040203dc0990d4a1024001908f00fe034c11e8fe90f5e) (q (ReplayFast.packedGroup 6 0x19bc18487548023004405280190d1e260a00cc00500120044052868f001e000c00d94490ce20eb4013814517d6181c9dc8557121e55bc2058789114e1ee44e982af27122f9a008c00f0006001400d800903b651241d68027028a18a42b6805b002215f402380cc802353245f5861b1eed0026013800f0036002400892e916d1002600480a50d1e260c00480a50ce2000c00283ad004e003c00d8be907be4ee41f083fd120a218483d8dd1076e1ff43ff832717da1ee403f4009800600141d68027001e051400d86290ada002400c801f013a011e0619216803f000c00d800f004e006401890af0c8e007a018cb6b005a026200ccb63215e2fa2004c003001e05140ce8003001e16ec013857b0036064400480191829009e01880a512fe01241f980270006003c0a2800507d20eb4349890320ee07ec070836d008e10aa024c02700620294001800f028a001403a8c6d215e0eb400d860701ea1ee42058789055e092a018c00f004e31b40018005075a18a4915809d009203648c9807a804f00140078057004e41dc02c8031014901663378003000a003c02b802720ee240c34981450d62067402c402780060fcc1d68693028a41940fd815101c2494c0df8091011601ec01340578102015c349800f002219bc06786ae810300143498003120641dc04380a5183a0204008860729f102061d68080810f240c83b800500061a4c00792b30c520eb40a281c3211205440b9809103ee009c070807b857210aa02bc66f00ae111c337869300ae1ac4001800f028a067400485ca80af001400183ad0d26240c83b807b00ae020619184030492368453f83792936009c0a882b91b1607da02bc00900ad01ee48288610006003c0a2819d001201ea010c09d004101fe3af947f057608cc090824d010d01ee5c583b7192d011e04687c3055d007e3838c14801f006c00f80470006003c09f83e9000a0eb4076807b17ce30341ea81ad04c901ee1f7831b17e25324a6d4075875a0fa41918da1003a29fc8cb8026808f034c00fc66f0006003c9428075083a007c03a800f014a000c03d807f07e61a4c09f86af008e2414a6c84ea80ff0fcc0b0841d2a0501ee0028f9f00ea1a4ca7886af1206241483b907b0006003c0028f9f00ea53c41d6813f07d203b403d4075803e0c6c349800f000600147cf8ce900b6023c50b8081120624141fb907720f601fc03a401f801e007c052866f0d26000c09f80ab0d5e240c482907720f6307405c83f3008e03ba05cc01f0156035200fc66f0006003c09f83e9000a0eb400f86a1017214c49e8943901c20f2c215401f800600147cf8c9b003e1f0426780f4813b4acc09f83e91dc61a240f880c9013a05a407540b98cde560c05c40ef9ada323a076c32328720f8a06ac6930cde1abc482907b1206239c83b8003000a029403d83ad1f3e035464d407b8d2600147cf807a81d7022c0e240ab8c0e0daa02dc40301d5015e38f8c9c808f000c1d083232a0613040a880e1257610ac1e09438801f011c055866f0006016c0768607001e02941fe80eb00ad03b60768607014a02ac33783cf0d76560c2b340ed81561a4c337902f08d22184482844727be023e1e7808e8157006c00280471f3e02acab193eb10d225649ef86010b9103ae124852c808f011c0888004808f19bc02386930d5e241483d80eb063603b2075c66f0d261abc482907b01d60f6423482651725011e00d80470d22191c5f78b6d27d621a44ac8600808f19bc357890510c241ec02380ef27c203e45b440efa6562d8a06ac32307c6061c6e5404796de4b045f8400f803e11a43088b92800b016c974800300b6051407785fb008e00140078693019e0eaca5287b90c0e0294001866f0e0e559469e8957119e285c3588557177a0d445e140cf800605142fd841d0f1a19bc34985fb019e0fdc0408bb502764f74689854504fe0942007c0050006016c0a280ef0bf6011c00d800f07565294061c7b90cde559469e89570b362db2007cb6927be305a002c00300b60514077804701aa030c1d5800f0cde17ec0018145294a1ee4303861b014a00145c88ca321161aa44ab8ca7106e0eda002c081142e0fdc0028904818717ec001866f0c0e02943c680c281ab016c023801b000619bc5f48b63075604044828a1717dd016e077805b0c0e03c202bc05707ee020405c40578c22323a007c00300ae003a02dc0d50d2619bc077804700b653c4267800281df03bc97480f281eb1a4c33786af120a41ecab280c2800b41ec4308b891ad6422c07a800481e7006c007800301de011c00480f28203218483d8d6b00a200b407ac7b908e503ce001814500fa19bc0ca86930d5e2414484907b118603cc1ee870727c255943ff8bb316f61ee43af94172aba2ec428087430aae10ba079c6930d5e241483d88610af6000c0c88a231716046c1db908b07ee325c3dc94f9074211ca077c01101aa1a4c33786af120a41ec48190770006003c07780f3008e01ea079c13f07d20c8c1d0817080af0eac1f0805681df0354349866f0d5e241483d890320ee011c00780ed01de3074078c3cf014903be00183ab07c21a4c33786af120a41ec07793e12aca1ee4078802b13b103c63e08bac81df000c02b8c8f26562e22076c0eb27c255943e08bb681d7326c9958b8a81ab011c069c01b0006034c004864681a7) (ReplayFast.packedGroup 6 0x1ec043869d1032204c40a913f0f921f443e68781011a34244cd855d02be18943168d0d16822cdc05b8c5b01aa1eaa046cbaf00fe015c6878d67010e206434e88150f02342c4de8cc901d21ddc40987cd227e01e403d83df1ad202fc2a5830f09aa219464a8c131096544ca48811501aa01f48ca4057975e01fc043869d00ae206409880a700f201ec5d7807f07be35a442f90db010e26f4685942f1991015e04680a700f201ec5d7807f07be021c02b8c131ad2217c86d8819137a342c06f8cc90d2a124a02bc07f175e01e403d80a709de07cc02b40a780fe2ebc0538d0882372074007411988022662088d4e1017503fe1fb945280f34e4403c40a7a71e021a03cc07f010e4e3c007807f272234240808cc91a16152c270869d1ace206403c8815048a304a03fc00f271e003c07f807b00fe040403c831517f501fe00780ff00f64ed4001807f1e36029203fc003072e04040078819227e0c5404681531b6a01fc0538cd881ff0444046810102324f5443288cd062a335c18e8c4301fe4ffc63d411982020c5466a4111862a0e2c1f781011fda3352084c8190d3a0632080c9bd001d03fe1cf834881f32c4c61540bb81f2416c05d905e81f303e43ec87e520ad03e682e87db209902ee3ef905480f3001403c40579a12015c60940ab8176000a009c1cb002602aa03dc0f9176201ec1f0932e81f301ec4de8315173900862708020811b03fc678808d01f24d0464440f9811a0c3c07c40ff811a26f418a8cbc81f326f465e40f588ae562c22a40f392221c540ae859709ce115a05bc3df0f82373430c8863016e20cc14487f081e31dc411c87c5266103be396911e81db207c00b402580a20c0200ec025003903ae0b2847681c30d9c291804d20fd036674d903509fa405206ac7490a6d034e91686c8818302fc0608026811f160404740cf8caa4aa2066c3970c2d03261f38280815302a40d4859d1249030e2ea86e28177066c05d819303423d0205dce1b032e3832054c1a90152125c23f8e36815338bc245901680ff0f64a9886dd01522282027d5090bb5009e03f80c316c61a7c0ea840d0192410440e85071ede401c39982f9004e01745c987c1276219241f0939515c62e2493c817d07a2108c20b8b750c322e1c19885e304823fca013c07f019220740618b63081a009c57193e51bb602ea013c19100fe03247b780c316c6410490c8b8d200e03843e485070eee054440e89bd05b6013c5c880cb004e2e542f1931b0d9a11543cb811c8187030c064cb8b019a01fa061c1f30186033c0648ae2819f01fc06180bb0cfe207c2dc40c380fe207c98d80c300fd032603f80c9171603364de953e81932d8c5ca8b91212e21c441a80e700fe207c05d869d0a0e01743bb8518817701fc05d80c916c6030e4de80c2819301fc40f83ff275102ee5ca8b9301762b8a061c0c315c64ec403f40c3970e2e4c03f881f0a0e02ec9c7877717222e545c784e1004215142a38e5d171902ee03f80bb271e2e3a05dcb910d2a159403f86751ede1f242838777137a2e1c27080bb111a234c5dd40bb8d2a159430c807f039e2d8c82081510b9a23b441a8bba817318dc49740ab839638340cf8f0c815319149ab409d8992010c22c40998d364c7a047c499115223cc047405f9f6216fc7cc4027804e4f9c7e940038006017a047c0030c4502360018cfc8113000c616408780063442040c003195901fe0018b9680f7000c5e040758ee208ba030c69d0d9a0184365405ba03a371a02cc819227d015ea0d83b680ab01545ba80c116fd015605e80bf186d01461de9294809f4bb4589404b8d064a82019c5bd13be0002015c02b0b8a401480587e320b100ae3dc88ff200a412c3f4900c804b000c8d5401d800652aa00dc003276a009200bc6370111003e0018024800b475492c804b00a606bc05490fe800700141f385950006150c0194003800a003c001866b0d1e16541f3801708161e247a2858d070e0acc862801d0ee61dac9ad945906b2438c69a818f01c2085439d879f0cde16f400086af120641dc02785a5272e172a00bc017062a006c0078005000641b4337877309de005c33582c12772240c482907721b641ec1cd89eb00aa2da407f908b1b76110c60b839300a1006e3378017000a003c335868f0c0e533c60a8555003613c45b492e9183100761f383a1003a00ac191927114fe0a42028cc171fa6304a024c13d0ccd011e0068454807305bc0e040319faa41ba015c3a10055009e34a835280431a64753401f897e257a00dc55527b60eda00cc019059a39fa00cc9f51fc9004646488df1fb9002601c820f027212c2003c3a30eb9001600880190036001401980090cde001c00b93b9120a2184186800f25822da200dc0050066002433780072772241483d80510f72006ca6b8be8803700240028033000e4ee400b89031122000c008814507c20eac4ec834b17ce0c7c3e5835f02222f4200ccd850005004600280070d1e00cc004800f29ae02ea007d1bb000500263378005000e00242dd841c80130014a678016800b001418d8008800b002400780a50d1e004400280270006006c5b1866f07b201d430394c902ea2f9a007c019000a000c007856d0c520eb40a2801e8033000c00d800f004e0024008800500b600640a2819d0061007e343802118d900665b194c917ce)))) (q (q (ReplayFast.packedGroup 6 0x3a601e8c2a81af003c8dd93b50012001406b8033007a026c80e855d01d201a403580fd1df63b647708eb902ae042a07ec06d01fa01a4035810f1d6e3bcc09c85bf1dd202940c0809c821f04fc0ab8eb51daa3b74085c26d06aa315207ec0fd02163bf409f8ef6821704bc0a18ef281fb3bec77a81411e0103e607c8eeb1dea04ec78040f981f23b9c0ae8ef681f304e40a18eec81c7058c03f8ccb063a311206bc0e3001e46ec9da8009000a035c80e855d2a31035e072810706c6035ca8c40e9937a039206bc55d01b6035c70d8e1702723852072c0e5063a110a071c00f276a00246fc811301c6157480e80e901db03b40b0814902623b9c8858eec81db3bac0af813d1e02442c77a40e9a5be245436b910901d23c040a68ef481d305240988ef681c73bec0b0814902623ba477991eb1df9035e15985170b1240741de8f6a8147393c729815d1ca900aea70802a80bf00047f187e30fc23ec2004c0090c6e003a004c00f001244a4316801b001218cc00283a5037a0ebc40e85071ede4cbc34e805f0e665134a4483c30d7a491c1118963021e527c7158459014502b60568182814706140514009801e002400289bd01ae1b0c07d92fe81af03eca8c40c3850e1e044d840a39c2a387409d8e1680bf1a74a7a95190d961a042d5402fa93e043a004c1b9037a002400786330c5a4ed402f808b0b82026c6158015005e35e48a486bd0d6e1bc42ae85ff0f8d022e4de94e280bf0d3415794fd2b1e017c6bc91490d861adc04583bd07ce0a12045c2af06960f140b9930480bf0d34020809b005f4e3c80e4009801e024404581bd036606e4319862d276a029400b802f0d7a1b0c35b805f0186137400480e91cfa035c97380ad1f461b8c333400989ba04ec0768103001239cc7a180d725ce171c05682ed0001002608182631fae0a740048e611e6e3cd406d82c11c99002609a879d02063d7c0048f1d086a3c3a004c117001212c405180e310ea43dc07e91711ccd03b609d82631d663abc75f8ec91fae0a7475e8ebb24d2220425840c38aba00ba02fc08b002e00bc35b86bd0c5a02949da8633012206cc02f86c3018603a60818ed081871b0c2fd82d70a2e39f202fc4dd14e63b0479d81031cd6035c97380ad0cce030c9cc8aa4805f06cc00b805f229218b405293b50c6602440458263037211d49c78a7301ae028c017813501d23c5c7c28117027600247d3829d1ead03a608581371d81017e79f810b1d6500be7ca810b1d85005e00289bd01f5001600b802f002e003c0808005200e03b41dd80f8800b005c002809501222aa4007869f1e6603a4919805f02d103a634f8819081a20543cb86cc800b003c34f8aa9014a3ccc00b9337000a04040748315063a2ddc61f8c45017e061c2d3846502c5061e2af8c4700b648cc0c340e9802e00cc080800f266e508c34f8aa9014a3ccc00280e91736332c62080bf031a157c666805b246602dc746826d1d0906368ce800e81d3003c002831316f61a7c7998c5d017e0f7c0e68aa9014a005c0808c5f0d2a03a4270818d0abe016c91980b701f239420c6c00f0d3e2aa405281010b4e0b140b1c163062a068a024c3ad0065005e024818d075a005a0c6c049001e1a7c206908e802f003c40c800f0d3e3ccc0028101002e4a2c32a85f5014a063413c80db031d063634f81d529c60f9c1d3840d07f605ca024c00f031a029434f810103aa206405c938f081a376c024836129ea1af40c7c1510afd063631690ca80f719fc2b6934d00f6199a0c5c169009a16b20c3c0b71cd906160c28f89027a3e620c2c14d02be3e0a0c1c50d09d9060634d822482fb1b5c23b411d8cfe18cc0b84081810226f408e408981f637e201bc123183200dc5f89341011100de18781231832015c6008089103e00da091c089062a048a02bc05718320c745ef4123937a300202bd33f17be0c645f8401180fe015c00888c08093475406f91df24b2048c024417b8c2a4d220bccf1f02f505ce36f881482d305e47cc8fb102723e2202fc51f08a900ce0b4800f036206f40b9923302ee1b34052855d00661a740b8867f14e605e402f92470f2e26c4a26417982f2050c0ae8f8282f33e5c09d8f8682ef2064007417382d2003c0d881bd02e605c20bad34902e7195430a93130efd05c634e93be82db3b1c76181391d8105ae07380b71d8504a605f80e70a960454423884920ee2184094941882d3003c0de892e82cb19fc8f14163999e0c4c630405f80be3d0a02bc4ab00ad058624d805682bf127402b415d8932015a042c08500ad056e2a9805682af153c02b4153892a015a0a8c60b00ad053624880568293123c02b4143891a015a0a0c48900ad04fe2438056827b121402b413b8906015a09cc48100ad04de23f8056826b118c02b4131894a015a097c49f00ad04b63a08056824b1d0c02b404fa5ea013a091c5e902450276385809c81e720644db40358cfe1a6c01a856d20fe1ce42d89109001603ca019c033105d0396072845b17a5039607280e7188d034e34d80d28107020c02b40118ce6004208ec31b2a81033618c831d192d02ae0e080aa8167015c0598f92816f117c02b40a98aba003a053c0a707320e541c78b34814f0334583408d89ae02a402b4087823a015a03fc43300ad01ee05884bc80f3188402bc07f175e359c02b8d0f00f2) (q (ReplayFast.packedGroup 6 0x9404d409d821a019404e8113044a4a4a04ec09d033600cc7b9409d813a066c7cc87eb013a01940cd8043206605ac79781ab0942033c2618911033905ae08680650336027481980430066049c6d9816b033206763f390368337010c03684b30135065e780887b1de906562b68184832701940c6402b88ee4c4c0154165935615b40d58164801f4d84007402f805e003a08ec11d001d063e360800e830f09ac007405980b2003a05cc0b9001d05d60ba800e82f705ec00740c38186003a0b8c171001d05960b2800e830b496c007407b80f6003a069c0d3001d03ce079800e8213042400740f581ea003a070c0e1001d060e72e800e819f033c007406180c2003a0c0c2d7001d05ce799800e80cf019c007416d886e003a0b5c2fd001d014e029800e80bb0174007406380c6003a0b1c20d001d05261d3800e828f1afc00741439ede003a0a0c523001d04fe8a5800e827332840074137a642003a09ad58d001d04be906800e825322d40074123a71e003a08bd31b001d045687f800e822746c400741118412003a087c507001d043634d800e82171adc00741078c4a003a082c633001d03fe318800e81fb18ac00740f18cfe003a076c69f001d03ae366800e81d31b2400740e78d86003a072c6bd001d038e341800e81af1a0400740cd8d3a003a063c72f21f646cc182408789b2021a05ec3e1069d00960d5802480fb04c40b0902a80e303ac72340658c5a003a025d13308ae01942d4402f93164102013c0c1194e02f45e140218202003c40c802103e603ec9c8807107e60084007855d0036000c9c881f300460e5c9748003010603ec1da80991bf23b0475f809f053e3b24025813b028e1784761402183e62ebc010800f0aba000c07d80230106009c01784431a262ed46fc80bf01a2392a017c027001e15740108003062a0fcc40c8cdd17420f5c9ea885f20ee367c0528059263633041978ce4804f003c0f980fb10322462010c1f3001e03ec0118021086e02940b58baf00420294007855d004e17c4007855d175e0084052802707e61a5c34e8819062a2e8405f93d510be21a483b8959183a07ec66080c3136232846b680cd03f9009e6668d13176a4e8c235886c80432ebc0f9800f01f61574011854500b218b40108027199a110c6898bb5017e19ec1db885f10ca41dc42588cd219e0454326807d09fe10c40b080ed203a380a013c3f30be20c545d0822d19810086007862d00b21574010876f20ee227c0138315173e274c65f4027801e18b4010876f20ee227c436886100b24f541ec83152b022e62010c0e70d32003c02c8baf03e603ec34e855d1032073c0118545005e2e6c5d9913909c219e4187802110da21c444680270eee232441a8563102a14ec06380d71fe202d409c84fe805f003c02c8baf0aba0f7c33e802f199603fc65d402f8d32003c5d7869d0aba20641fc9139005e514c4368c9710c2078c05a80d7260a20543e887cd0f021bc409040d78d3a20641de83c700a248c43b5879304be203a066c14501e1022ea168a508103022c81480811c8d02e633f86310b4616442d0952e815f408c7f290351e0639347f740a380f20b9a01dc03b087d026622194db03fa048a045c0d70292058480c4081827a40e203bc081192d01be1b785a90dae019400a910880cb1b6422684ec80ab05cc40940359c3a015470d4031a216044488440298052082c057402f83fe40ba012d46d16bd0076045801c8047157c0074005800a005e05c800e800b008c00b8031000a42dc8a44023806253d400bc025000a002400791bb276a00c401780170aba00d43cb879d0f4201bc04c8103014601dc07d8c9301ae38d47168e251c8a390c03284fd0046033402890c481af385409c8e388147435425b83051c0e37fc6fd82ef01c5026603780e921aa12dc18280e51bd901be086810700de058406b84b71c9d01be0868e031d2612dc0514035805e00d408680fd013201ba07ec16102623a5201ac02f0afe26f407d80e5006903ae724815d1c61035e086816102923a42051c13d1d350266086815f1d2501be750810d1c8101560ae8e14806b37fc0ae8e04804b001485b8009001e46ec9da8031005e0094a71803501d60412012c00f0aba001485b8033001246ec9da8031005e00943c9879d00aa0264a1180e5131e035c05140558f3a42dca83958f03a2039407c4025800a42dc00482e12a0e563c01280e502d900be01790b700dd00be04580550aba0b8401791668133173c1de90e880df1454949806b006a0b8402ac55d222500d6a7194d1060a157403780551941005e00b8031001200d404c807780ee041c07e4099813200d4004810594be05a206bc0d7062a311405f8b7681fb380c03b8149021a394204cc035002e00c400791bb276a001404c810301ca0c14650802583a20acc0124099801205b203bce0301d2040c70081391bfd00d600780350ada10da01ac00f237600240188017006a538c33f85b10b5e0d14170879f013210da01ad0d50cfe35e41b181a7060a005403b869b0ada148c08293fd006a0d142f284ed0a160b840454017802e003a074cdf11be604e46fa40d798be2dec5eb8c4f18ba0f7c07f406f863a0c640668085193204a40134031801e4ed400280d70b56035c002949f01ae0014004800f01d245f407d93b523460acc03787730061) (ReplayFast.packedGroup 6 0x17842c48f0b1df204ec77840098046001405480030106003c0e980a30012046c0948137014201147dd8e210bc2007c04f829f016500260118005004202a40018083001e5394a6e80090017008c1f580e303a602a400280cd02ee38847c0808b053e0054005806d04b6012c059400f8046001405480030106003c014802b01ce388400780050152008c014802b01ce034473e8103001d00ae01180050152000c0418e1b01a2040c7384029800a028a007c0fb000a02a40018023001e020c6b18df900de1784919806d10f6003401d8a9302690096539801b820e00aa007c025016a006c00280a90046006404f804308ae01d4007402581f6001405480030046020c72580d11bf1006e07d80230032006c03e8ec080370014011809f0152034407d879d0f420a741708e590152003a00cc023000a02a400180830111003e010802c80130e5c2214001801e05dc066805d0046002407e800101be052420680290f1e488400c80c30e221c4c046801b069a0dc48e9401b881a061c002803f228e474a00cc01902ee003c000814901be1e0400480fd289a006a00cc177019a000400480fd081a07541f38055056a014a000c123001203f408080fb00321d3c007875f02ee008c0028025021203743d48189005e45241f380a505aa024c04a925d101a0002017c023025d009608080fb0046005c06d91488033040400c800f02ee033400294e30ee2030c05393628037048c3ba401982ee003c0a193910802043c08080230306048c9aa919901b6513401780fb2291003e00c8177019a1d2c061801b01be05243c0825f001d006e0bb80cd00321d2c061874f000a006c1c291fb014d006e0bb80cd00321d2c0618005004a06243a7801b175e0ec479c402582ee008c0c1401b82ee008c0c18177019a00643a580c30e9e001400d91fb014a040400c8177019a1d2c061805d000a01dc0ac8155055a00dc5fb83f129b5006e08c83b08033008c0bb87aa802f038c097400f800a4754a1580528013008c0c64005802e002400780a50072011c0548005249200348968063001603dc96f908d02a2380a002c0052376006401c80470f3a006c054801d0092016c0198025059e01440778750800b001400cd3ab04c605440078039008e55a43cb879d003602a4024829d052e019406d8019018203647518ea5009e3a1a032c04700920a5c14e826302a2003c01c95690f2e1e743d0873f01520b041708067015e01940c090391fce39347fa40659e0a065c76c804f8ea602dc49d4049801e00e402395690f420202023c00f02da05a401c8047015204745394047807202a4043804900a604740234049801e02940a8804902a2013c01c8065275604040108bff062a305a032c02117b9013e04281251c81012605b8177207100e6004818c804b1cc41678750801f043403281730036009400b810d00e229cc899803902ee0404027807329c6003c01080491b6101ce012801700e20d5c032912d02ee29cc22a81010016133c05d918f22260a9201cc065007101c60bb8116804b00940bb801700e60194038402580e6019400b802508ba05a2039c19300e6005c03287a1013621ec0ba80d302de06ac384802102f200da04dc065002e064c3d0808100ca005c0c987a100361e5c3ce80a9221a4b5c063901d02f6071c54b83ab075a0b84a71407380ca05140ca4049815200b409c4001800210e47a44027804e041407f809f00e6012407f810702d901ce066810701fe03c40bb812f0f2e03cc4d8807280ef048c001404980ee0232013c177009202a407f9113020e009c2d185a107c202f4a7f94f3079a0252013c5a30b42041407f809f020e029404d8003222602e41d892e90192036c04184e51c2e37bc05b8026813701240858da912b902560668054809b03c4097401f81ca042c970804d0b46145c284801f0cce1b6c04a811f00ca15e204ac04d127a5542049c0e301ae4072037c4e5021a01bc07a800d0016442454986d708a6165c070406f80de44ca048c397072233d2047c45500bd01f6761813b1d9101de073805e807b04340789118806b00d401e815f02623e1a038c07100fa41340af902880bf017c81d901902be38e2034c66300d1017e02f813b029a38c2034c59312a1017e724813d2055015e0758049820a03fc0a38060808315c431f403d806a3ec40b08f8880330064170807680570434078828e804b043403281730056009404a809100ca115c22a817d02c900ee7608ec702ba3b22015c03b004a00f40248065008202540154041812a0194086856d030a06ac212403d8076009404a806502d100ee0c987a110f63e8a003c121036a001a012c065007600940c6403b80ca0434034806d094219540bb80e8804b0274012803300ca064404d8093007e058c0e1803b007a3ca47938f2b10f60574796403d8b7600f439f80cf0bda01047fc87df1ff501060478f76807b01042f68ff7007a3ff2020cf7910f61e84069403b80ca00cc04d803f038600ec2f6887b00bd00ee019803f02c6010404e802500ca3e0c01d8fdf1e4a00f62c0802100ad00ee01f8f1500ca0274012803d007e133c0b58a5f1f061c1408a8f651f2e39b4133858109622e0443e80bf116200ea0b5c033012601940c540cf9fee3ff47ff808f1e51026e011809a804b043403280f1022615b41128259030a))) (q (ReplayFast.packedGroup 5 0xa647b38fa71eae0c5418d8723048604b4a0f400f800e005a005c059001500265d7800b000e0634008838b07de03f40038113020205dc1ae809901f6003c004400b800a001c0054011800e00140808177000203ac030835d001a12b2001c009000e00140008123013e000c0ab80831c31003e0ab8ec4801b055c004400b800205dc0304009975e048c003801700160024006810117420fc40028365000500360808009000a000c6c48007009a1b1a004cbb50002001400180090bf605dc003800b0c7e346c89f809102561f04995836912a6238416181532002410c19e8f30801705dc0038056801305dc07580078012061c00380a90046002c007800d2466139401a400f800e002407681d50152008c00680130bce05fc90c800f2212044437080108027002407681d50152008c0028205083e209c27980cb162601ec2f995510155003e006802300120754054800701da179c0bf921922121b840078011812e063c01e8030801f0034011800902fe442437085e703aa02a4037800b000e003c0029257078e0044078801b032a045c01e81410f3e02b419e82e32a2a0aac00e40118012495c1e2802322120754054806f0016001c00294e1006a03142f0400d8012002c00380a9004600440098455001a014a009c0f102e100460118168801700243cb87a101bd001e0049259000e1e4c00480e701bd001e00780e5001203b401181d50022199c0098007000a005400580e70f46006420f816704320bfc2ec80690469006601180e7001e004400387a326060014072800901da075433380a901962c4c047859100bd004e0028023002a002c00480ed0152000c04f8012800f001401180e5001203b40ea8667002a002c05480030f2e1e7400c80070027009c31f916f27de107c1d88b13029e004a003c005002a03b43a4874d000e03543ae82a90a4900562b98014800f03b40ea8005000d006607681d5000a027c06587490e9a001e20f80070bb200562b7863e8023002492c80b100a5003e29f8008801715d402040098202008400a94e529ba008c00280a90006020c0078009072e002a004c023000a02a400180790032003c0718021002a53941f5808b00d601b400480fb182e2fe40088ef51fe202dc3cb80a5004a03e2008c015004253940548c150046001400180790032003c07183eb011601aca6e80090106074c07d854504b604cc093801f016a052c60c807f00221f04115873f1dde0cf415140198012006200ac11b0012008c00280a90006020c07d8015013e382200ac00f07ca046c20c83c7025204dc02280a10012008c00280a90006020c07d80a9004600147049485053e) (q (ReplayFast.packedGroup 1 0x3340078009000e000c09f8173001a056c009400d800e05dc7d74003801a000a009cbab1b123402001c0830012000c13180071c320e5c7ba8293236a) (ReplayFast.packedGroup 0 0x45d780108003002c000800500ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35952 : (runProg 6 (evenMask 217) (s35952,get4 s35952 0) p35952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h62 h64 h72 h80 h90 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R Z3183 u61 61) 62),(R Z7711 u64 64),(R u1 Z3 1)⟩,⟨Z768,Z4226,Z768,Z768⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5228,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u60 Z2245 60),Z6739,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u8 Z158 8),Z3498,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1004,Z4515,Z1004,Z1004⟩,⟨Z1820,Z5424,Z1820,Z1820⟩,⟨(R u109 Z2357 109),Z6954,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3756,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1195 u88 88),Z4930,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1947,Z5673,Z1947,Z1947⟩,⟨(R u49 Z2530 49),Z7152,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z557,Z4083,Z557,Z557⟩,⟨Z1411,Z5081,Z1411,Z1411⟩,⟨Z2151,Z6198,Z2151,Z2151⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7748,(R u65 Z30 65)⟩,⟨(R Z904 u26 26),Z4322,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2262 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R Z193 u72 72),Z3615,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1036 u88 88),Z4536,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1836,Z5464,Z1836,Z1836⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7016,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1278 u26 26),Z4960,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨(R u49 Z2578 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z580,Z4126,Z580,Z580⟩,⟨(R u90 Z1442 90),(R Z5107 u103 103),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2176,(R (R Z6334 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u120 Z2883 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z7802 u64 64),(R u65 Z64 65)⟩,⟨Z941,Z4346,Z941,Z941⟩,⟨Z1749,Z5329,Z1749,Z1749⟩,⟨(R Z2293 u124 124),Z6863,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u8 Z263 8),Z3653,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨Z1856,(R Z5524 u103 103),Z1856,Z1856⟩,⟨Z2475,(R (R Z7072 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R u90 Z1351 90),Z5002,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2002,Z6030,Z2002,Z2002⟩,⟨(R u60 Z2642 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4156,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),Z5152,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2199,Z6426,Z2199,Z2199⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7477 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,Z4393,Z988,Z988⟩,⟨Z1772,Z5366,Z1772,Z1772⟩,⟨(R u109 Z2322 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨(R Z1144 u88 88),Z4905,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z5553,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2511 113),Z7121,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z531,Z3938,Z531,Z531⟩,⟨Z1383,Z5057,Z1383,Z1383⟩,⟨(R (R Z2078 u72 72) u103 103),Z6106,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u62 Z2742 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4198,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u90 Z1527 90) 93),Z5202,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨Z2224,Z6614,Z2224,Z2224⟩,⟨(R u60 Z3061 60),(R Z7538 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3245 127),(R Z7717 u64 64),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4235,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5249,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2249,(R Z6747 u64 64),Z2249,Z2249⟩⟩,⟨⟨Z165,Z3505,Z165,Z165⟩,⟨(R u24 Z1008 24),Z4519,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,Z5444,Z1824,Z1824⟩,⟨(R u109 Z2364 109),Z6966,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3761,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1199 u88 88),Z4941,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1951,Z5708,Z1951,Z1951⟩,⟨(R u113 Z2550 113),(R Z7157 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z561,(R Z4091 u103 103),Z561,Z561⟩,⟨Z1419,Z5090,Z1419,Z1419⟩,⟨Z2158,(R (R Z6298 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7447 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3323,(R Z7753 u64 64),Z35⟩,⟨(R Z908 u26 26),Z4328,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2272,Z6839,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),(R Z4560 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1843,Z5474,Z1843,Z1843⟩,⟨Z2440,(R Z7021 u64 64),Z2440,Z2440⟩⟩,⟨⟨Z460,Z3811,Z460,Z460⟩,⟨(R u93 Z1292 93),Z4969,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z5789 u103 103),Z1975,Z1975⟩,⟨(R u49 Z2591 49),Z7239,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4135,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1450 90),Z5127,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2180,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2180,Z2180⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7463 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,Z7820,(R u65 Z68 65)⟩,⟨Z967,Z4352,Z967,Z967⟩,⟨Z1753,Z5333,Z1753,Z1753⟩,⟨(R u45 Z2299 45),(R Z6873 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z282,Z3672,Z282,Z282⟩,⟨(R u24 Z1107 24),(R Z4623 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1860,Z5532,Z1860,Z1860⟩,⟨(R Z2484 u80 80),(R (R Z7076 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,⟨(R u90 Z1355 90),Z5006,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2032,Z6046,Z2032,Z2032⟩,⟨(R u120 Z2661 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4162,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),Z5160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2210,Z6514,Z2210,Z2210⟩,⟨Z2999,(R (R Z7484 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z4470,Z992,Z992⟩,⟨Z1788,Z5375,Z1788,Z1788⟩,⟨Z2329,(R (R Z6935 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z310 8),Z3718,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z5561 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2515 113),Z7129,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,⟨Z1389,Z5062,Z1389,Z1389⟩,⟨(R u45 Z2096 45),Z6130,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2763 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4208,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u90 Z1532 90) 93),Z5211,(R u93 (R u90 Z1532 90) 93),(R u93 (R u90 Z1532 90) 93)⟩,⟨Z2231,Z6682,Z2231,Z2231⟩,⟨(R u60 Z3068 60),Z7582,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3259 u125 125) 127),(R Z7732 u64 64),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4260,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5253,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u60 Z2254 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z181,Z3572,Z181,Z181⟩,⟨Z1019,(R Z4523 u103 103),Z1019,Z1019⟩,⟨Z1828,Z5448,Z1828,Z1828⟩,⟨(R u45 Z2384 45),Z6992,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3765,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 Z1206 24),Z4946,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨(R u113 Z2554 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,⟨(R u60 Z1423 60),(R Z5094 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2164,(R (R Z6310 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u120 Z2868 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,(R Z7775 u64 64),(R u1 Z40 1)⟩,⟨(R u90 Z923 90),Z4333,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1712,Z5315,Z1712,Z1712⟩,⟨Z2279,(R Z6847 u64 64),Z2279,Z2279⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1065,Z4568,Z1065,Z1065⟩,⟨Z1847,(R Z5482 u103 103),Z1847,Z1847⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7052 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z484 u26 26),Z3818,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1337 90),Z4973,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1984,(R (R Z5970 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u113 Z2605 113),(R Z7271 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,⟨(R Z1464 u124 124),Z5138,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2184,Z6366,Z2184,Z2184⟩,⟨(R u113 Z2927 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z87,Z3418,(R Z7829 u64 64),Z87⟩,⟨Z971,Z4380,Z971,Z971⟩,⟨Z1757,Z5353,Z1757,Z1757⟩,⟨(R (R u45 Z2312 45) u61 61),Z6892,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z292,Z3680,Z292,Z292⟩,⟨Z1127,(R Z4628 u103 103),Z1127,Z1127⟩,⟨Z1864,Z5536,Z1864,Z1864⟩,⟨(R u49 Z2493 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R u90 Z1359 90),(R Z5021 u103 103),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u8 Z2039 8),Z6066,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2678 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4167,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5193,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2214,Z6546,Z2214,Z2214⟩,⟨(R u127 Z3042 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z996 24),(R Z4483 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1800,Z5385,Z1800,Z1800⟩,⟨(R u45 Z2333 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z340,Z3724,Z340,Z340⟩,⟨(R u24 Z1158 24),Z4916,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1930,Z5653,Z1930,Z1930⟩,⟨(R u113 Z2521 113),(R Z7136 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z6146,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2773 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z722,Z4212,Z722,Z722⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2237,Z6721,Z2237,Z2237⟩,⟨(R u60 Z3076 60),Z7614,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u120 Z3298 120) 127),(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4280,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5261,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2258 60),(R (R Z6785 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3591,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1029,Z4531,Z1029,Z1029⟩,⟨Z1832,(R Z5456 u103 103),Z1832,Z1832⟩,⟨(R u45 Z2397 45),(R Z7000 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3773,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4955,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨(R u113 Z2558 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z573,Z4104,Z573,Z573⟩,⟨(R u60 Z1433 60),Z5103,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2171,(R (R Z6321 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u120 Z2874 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R Z7781 u64 64),(R u1 Z44 1)⟩,⟨(R u90 Z927 90),(R Z4340 u103 103),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1734,Z5320,Z1734,Z1734⟩,⟨(R Z2289 u124 124),(R Z6855 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z255,Z3645,Z255,Z255⟩,⟨(R u93 Z1082 93),Z4594,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5494,Z1851,Z1851⟩,⟨Z2467,Z7061,Z2467,Z2467⟩⟩,⟨⟨Z492,Z3824,Z492,Z492⟩,⟨(R u90 Z1347 90),Z4993,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z1998,Z5994,Z1998,Z1998⟩,⟨(R u113 Z2615 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z606,Z4151,Z606,Z606⟩,⟨(R u29 Z1475 29),Z5142,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2188,Z6390,Z2188,Z2188⟩,⟨Z2946,(R (R Z7472 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z7840,(R u1 Z92 1)⟩,⟨Z983,Z4388,Z983,Z983⟩,⟨Z1762,Z5358,Z1762,Z1762⟩,⟨(R u109 Z2317 109),(R Z6900 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3703,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1140,Z4655,Z1140,Z1140⟩,⟨Z1868,Z5544,Z1868,Z1868⟩,⟨(R u113 Z2507 113),Z7100,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z522,Z3879,Z522,Z522⟩,⟨Z1374,(R Z5029 u103 103),Z1374,Z1374⟩,⟨Z2067,Z6082,Z2067,Z2067⟩,⟨(R u113 Z2713 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4192,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5198,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2219,Z6574,Z2219,Z2219⟩,⟨(R u60 Z3054 60),Z7516,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1000 24),Z4488,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1815,Z5420,Z1815,Z1815⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6943 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3737,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1190,Z4925,Z1190,Z1190⟩,⟨Z1937,Z5657,Z1937,Z1937⟩,⟨(R u49 Z2525 49),(R Z7144 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z551,Z4075,Z551,Z551⟩,⟨Z1407,Z5076,Z1407,Z1407⟩,⟨Z2133,(R Z6166 u64 64),Z2133,Z2133⟩,⟨Z2806,(R (R Z7438 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z747 u16 16),Z4220,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z5224,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2241,(R (R Z6733 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7690,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3242 127),Z7712,(R u1 Z6 1)⟩,⟨(R Z771 u80 80),Z4227,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2246,Z6741,Z2246,Z2246⟩⟩,⟨⟨(R u8 Z159 8),Z3500,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1005,Z4516,Z1005,Z1005⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u109 Z2359 109),(R Z6958 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3758,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1196 u88 88),Z4931,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1948,Z5675,Z1948,Z1948⟩,⟨(R u49 Z2531 49),Z7153,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z558,Z4084,Z558,Z558⟩,⟨Z1412,Z5082,Z1412,Z1412⟩,⟨Z2152,Z6206,Z2152,Z2152⟩,⟨(R u120 Z2817 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z7749,(R u65 Z31 65)⟩,⟨(R Z905 u26 26),Z4325,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2264,Z6799,Z2264,Z2264⟩⟩,⟨⟨Z194,Z3616,Z194,Z194⟩,⟨(R Z1037 u88 88),Z4555,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,(R Z5465 u103 103),Z1837,Z1837⟩,⟨(R u109 Z2421 109),Z7017,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z4961,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z1972,Z5733,Z1972,Z1972⟩,⟨(R u49 Z2579 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,⟨Z1444,Z5108,Z1444,Z1444⟩,⟨Z2177,(R (R Z6338 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3366,(R Z7816 u64 64),(R u65 Z65 65)⟩,⟨Z958,Z4347,Z958,Z958⟩,⟨Z1750,Z5330,Z1750,Z1750⟩,⟨(R Z2294 u124 124),Z6864,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z265,Z3656,Z265,Z265⟩,⟨(R u24 Z1096 24),Z4603,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1857,Z5525,Z1857,Z1857⟩,⟨Z2478,(R (R Z7073 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u90 Z499 90),Z3861,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1352 90),Z5003,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2003,Z6034,Z2003,Z2003⟩,⟨(R u60 Z2648 60),(R (R Z7301 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4158 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5157 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2204,Z6430,Z2204,Z2204⟩,⟨(R u90 Z2982 90),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z4395,Z989,Z989⟩,⟨Z1774,Z5367,Z1774,Z1774⟩,⟨(R u109 Z2324 109),(R Z6931 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3712,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1145 u88 88),Z4906,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1885 45),Z5554,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2512 113),Z7124,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z536,Z4050,Z536,Z536⟩,⟨Z1384,Z5058,Z1384,Z1384⟩,⟨Z2083,(R (R Z6110 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 Z2751 62),(R (R Z7413 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z695 u16 16),Z4199,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5203,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2225,Z6630,Z2225,Z2225⟩,⟨(R u60 Z3062 60),Z7546,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3246 127),Z7720,(R u65 Z19 65)⟩,⟨Z776,Z4254,Z776,Z776⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5250 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u60 Z2250 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z175,Z3506,Z175,Z175⟩,⟨Z1009,Z4520,Z1009,Z1009⟩,⟨Z1825,Z5445,Z1825,Z1825⟩,⟨(R Z2381 u126 126),(R Z6970 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3762,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 Z1202 24),Z4942,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1953,(R Z5709 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2551 113),(R Z7162 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z562,(R Z4092 u103 103),Z562,Z562⟩,⟨(R u60 Z1420 60),Z5091,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2159,(R (R Z6305 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u127 Z2828 127),(R (R Z7448 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,(R Z7758 u64 64),(R u1 Z37 1)⟩,⟨(R u90 Z920 90),Z4330,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2273,Z6840,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),Z4563,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1844,Z5475,Z1844,Z1844⟩,⟨(R Z2456 u64 64),(R Z7026 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z472,Z3813,Z472,Z472⟩,⟨(R u93 Z1293 93),Z4970,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z5790 u103 103),Z1976,Z1976⟩,⟨(R u113 Z2602 113),Z7241,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z593,Z4136,Z593,Z593⟩,⟨(R u90 Z1451 90),Z5129,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2181,Z6350,Z2181,Z2181⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7464 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z7821,(R u65 Z69 65)⟩,⟨Z968,Z4374,Z968,Z968⟩,⟨Z1754,Z5334,Z1754,Z1754⟩,⟨(R u45 Z2302 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z283,Z3674,Z283,Z283⟩,⟨(R u24 Z1108 24),(R Z4624 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1861,Z5533,Z1861,Z1861⟩,⟨(R Z2485 u80 80),(R (R Z7077 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u90 Z504 90),Z3868,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1356 90),Z5007,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u8 Z2034 8),Z6050,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2666 120),Z7351,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,⟨(R u93 Z1493 93),(R Z5165 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2211,Z6534,Z2211,Z2211⟩,⟨(R u60 Z3009 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z4472,Z993,Z993⟩,⟨Z1789,Z5376,Z1789,Z1789⟩,⟨(R u45 Z2330 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z317,Z3719,Z317,Z317⟩,⟨(R u24 Z1151 24),Z4912,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1917 109),Z5566,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2517 113),Z7130,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,⟨Z1391,Z5064,Z1391,Z1391⟩,⟨Z2107,Z6134,Z2107,Z2107⟩,⟨(R u120 Z2764 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4209,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z5212,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2232,(R Z6686 u64 64),Z2232,Z2232⟩,⟨(R u60 Z3072 60),Z7590,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3260 u125 125) 127),Z7733,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4268,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5258,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2255,(R (R Z6782 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z182,Z3575,Z182,Z182⟩,⟨Z1023,(R Z4524 u103 103),Z1023,Z1023⟩,⟨Z1829,Z5449,Z1829,Z1829⟩,⟨(R u45 Z2386 45),Z6994,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3767,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4947,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1961,(R Z5717 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2555 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z567,Z4098,Z567,Z567⟩,⟨Z1430,Z5095,Z1430,Z1430⟩,⟨Z2165,(R (R Z6313 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u120 Z2869 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z7776,(R u1 Z41 1)⟩,⟨(R u90 Z924 90),Z4334,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1723,Z5316,Z1723,Z1723⟩,⟨Z2281,Z6848,Z2281,Z2281⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u93 Z1070 93),Z4572,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z5483 u103 103),Z1848,Z1848⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7053 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z486,Z3820,Z486,Z486⟩,⟨(R u90 Z1341 90),Z4974,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1989,Z5974,Z1989,Z1989⟩,⟨(R u113 Z2612 113),(R Z7277 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z600,Z4146,Z600,Z600⟩,⟨(R u29 Z1468 29),Z5139,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2185,Z6374,Z2185,Z2185⟩,⟨(R u113 Z2933 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,Z7830,(R u1 Z89 1)⟩,⟨Z979,Z4384,Z979,Z979⟩,⟨Z1759,Z5354,Z1759,Z1759⟩,⟨(R u109 Z2313 109),Z6894,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z293,Z3682,Z293,Z293⟩,⟨Z1128,(R Z4631 u103 103),Z1128,Z1128⟩,⟨Z1865,Z5537,Z1865,Z1865⟩,⟨(R u49 Z2495 49),Z7082,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z518,Z3876,Z518,Z518⟩,⟨Z1360,Z5022,Z1360,Z1360⟩,⟨(R u8 Z2043 8),Z6070,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u49 Z2682 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4168,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5194,Z1500,Z1500⟩,⟨Z2215,Z6550,Z2215,Z2215⟩,⟨(R u127 Z3043 127),Z7490,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R Z4484 u103 103),Z997,Z997⟩,⟨(R Z1812 u103 103),(R Z5391 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2334 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z343,Z3726,Z343,Z343⟩,⟨Z1161,Z4921,Z1161,Z1161⟩,⟨Z1931,Z5654,Z1931,Z1931⟩,⟨Z2522,Z7137,Z2522,Z2522⟩⟩,⟨⟨Z547,Z4067,Z547,Z547⟩,⟨Z1401,Z5068,Z1401,Z1401⟩,⟨(R u109 Z2121 109),Z6150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2776 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z724,Z4215,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2238,Z6722,Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),Z7615,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R u120 Z3299 120) 127),Z7741,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4289,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5262,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2259 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3594,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1030,Z4532,Z1030,Z1030⟩,⟨Z1833,Z5457,Z1833,Z1833⟩,⟨(R u109 Z2409 109),Z7002,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4957,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨Z2574,(R (R Z7196 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,⟨(R Z1434 u26 26),Z5104,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2173,(R (R Z6322 u16 16) u80 80),Z2173,Z2173⟩,⟨(R u120 Z2877 120),(R (R Z7456 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R Z7786 u64 64),(R u1 Z45 1)⟩,⟨(R u90 Z929 90),Z4342,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1735,Z5321,Z1735,Z1735⟩,⟨Z2290,Z6856,Z2290,Z2290⟩⟩,⟨⟨Z256,Z3649,Z256,Z256⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z5521,Z1853,Z1853⟩,⟨Z2469,(R (R Z7068 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u90 Z495 90),Z3825,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1348 90),(R Z4994 u103 103),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1999,Z5998,Z1999,Z1999⟩,⟨(R u113 Z2616 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z607,Z4152,Z607,Z607⟩,⟨(R (R u29 Z1483 29) u61 61),Z5143,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R Z7841 u64 64),(R u1 Z99 1)⟩,⟨Z984,(R Z4390 u103 103),Z984,Z984⟩,⟨Z1763,Z5363,Z1763,Z1763⟩,⟨(R u109 Z2318 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3706,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1141,Z4656,Z1141,Z1141⟩,⟨Z1869,Z5546,Z1869,Z1869⟩,⟨(R u113 Z2508 113),(R Z7106 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,⟨Z1377,(R Z5030 u103 103),Z1377,Z1377⟩,⟨(R u120 Z2068 120),Z6086,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2719 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z671,Z4194,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5199,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2220,Z6578,Z2220,Z2220⟩,⟨(R u60 Z3055 60),Z7520,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z139,Z139⟩,⟨(R u24 Z1001 24),Z4491,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1817 u103 103),Z5421,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2338 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3738,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1191,Z4926,Z1191,Z1191⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R u49 Z2526 49),Z7145,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,⟨Z1408,Z5077,Z1408,Z1408⟩,⟨Z2136,(R (R Z6173 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7439 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4222 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),Z5225,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7695,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3243 127),Z7715,(R u1 Z7 1)⟩,⟨(R Z772 u80 80),Z4228,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2247,Z6742,Z2247,Z2247⟩⟩,⟨⟨(R u8 Z160 8),Z3501,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u24 Z1006 24),Z4517,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨(R u109 Z2360 109),Z6962,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3759,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1197 u88 88),Z4938,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1949,(R Z5681 u103 103),Z1949,Z1949⟩,⟨(R u49 Z2532 49),Z7154,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z559,Z4087,Z559,Z559⟩,⟨Z1413,Z5083,Z1413,Z1413⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7445 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7750,(R u65 Z32 65)⟩,⟨Z906,Z4326,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5279,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2269,Z6811,Z2269,Z2269⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),Z4556,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,Z5468,Z1838,Z1838⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7018,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z455,Z3800,Z455,Z455⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4967,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z1973,Z5738,Z1973,Z1973⟩,⟨(R u49 Z2587 49),Z7206,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4132,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1445,Z5109,Z1445,Z1445⟩,⟨Z2178,(R (R Z6341 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7461 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3370,Z7818,(R u65 Z66 65)⟩,⟨Z959,Z4350,Z959,Z959⟩,⟨Z1751,Z5331,Z1751,Z1751⟩,⟨(R u45 Z2297 45),Z6865,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z267,Z3660,Z267,Z267⟩,⟨Z1105,Z4604,Z1105,Z1105⟩,⟨Z1858,Z5526,Z1858,Z1858⟩,⟨Z2482,(R (R Z7074 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u90 Z501 90),Z3863,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1353 90),(R Z5004 u103 103),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨(R Z2651 u56 56),(R (R Z7303 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z615,(R Z4159 u103 103),Z615,Z615⟩,⟨(R u93 Z1489 93),Z5158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2207,Z6434,Z2207,Z2207⟩,⟨(R u90 Z2992 90),(R (R Z7481 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z990 24),Z4396,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1782,Z5368,Z1782,Z1782⟩,⟨(R u109 Z2326 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3715,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨(R u45 Z1886 45),(R Z5559 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2513 113),(R Z7127 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z539,Z4051,Z539,Z539⟩,⟨Z1385,Z5059,Z1385,Z1385⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2754 62),(R (R Z7414 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z696,Z4206,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5208,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2229,Z6654,Z2229,Z2229⟩,⟨(R u60 Z3066 60),Z7547,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3255 127),Z7721,(R u65 Z20 65)⟩,⟨Z830,Z4256,Z830,Z830⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5251,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2251,(R (R Z6764 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z176,Z3525,Z176,Z176⟩,⟨Z1017,(R Z4521 u103 103),Z1017,Z1017⟩,⟨Z1826,(R Z5446 u103 103),Z1826,Z1826⟩,⟨Z2382,Z6983,Z2382,Z2382⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3763,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 Z1203 24),Z4943,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z563,Z4095,Z563,Z563⟩,⟨Z1421,Z5092,Z1421,Z1421⟩,⟨Z2160,(R (R Z6306 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u127 Z2831 127),(R (R Z7449 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,Z7769,(R u1 Z38 1)⟩,⟨Z921,Z4331,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5293,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2275,Z6841,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z4564,Z1042,Z1042⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨(R Z2457 u16 16),(R Z7030 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z481,Z3816,Z481,Z481⟩,⟨(R u90 Z1335 90),(R Z4971 u103 103),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1982,Z5797,Z1982,Z1982⟩,⟨(R u113 Z2603 113),Z7242,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,⟨(R u90 Z1453 90),Z5131,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨Z2893,(R (R Z7466 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R Z7822 u64 64),(R u65 Z70 65)⟩,⟨Z969,Z4378,Z969,Z969⟩,⟨Z1755,Z5335,Z1755,Z1755⟩,⟨(R u45 Z2303 45),Z6887,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z290,Z3675,Z290,Z290⟩,⟨(R u24 Z1111 24),(R Z4626 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1862,(R Z5534 u103 103),Z1862,Z1862⟩,⟨(R Z2486 u80 80),(R (R Z7078 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u90 Z505 90),Z3873,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1357 90),Z5015,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2035,Z6058,Z2035,Z2035⟩,⟨(R u120 Z2667 120),(R Z7382 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4164,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5166 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2212,Z6538,Z2212,Z2212⟩,⟨(R u127 Z3037 127),(R (R Z7486 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z994 24),Z4478,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1791,Z5377,Z1791,Z1791⟩,⟨(R u45 Z2331 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z319,Z3721,Z319,Z319⟩,⟨(R u24 Z1154 24),Z4914,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1920 u103 103),Z5567,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2518 113),Z7131,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z544,Z4062,Z544,Z544⟩,⟨Z1394,(R Z5065 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z6138,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2770,(R (R Z7421 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z720 u80 80),Z4210,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨Z2235,Z6713,Z2235,Z2235⟩,⟨(R (R u60 Z3073 60) u64 64),Z7612,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3261 u125 125) 127),Z7734,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4270,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5259,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 Z2256 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z187,Z3585,Z187,Z187⟩,⟨Z1024,Z4527,Z1024,Z1024⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R u45 Z2393 45),Z6995,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3769,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4952,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R u113 Z2556 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z568,Z4099,Z568,Z568⟩,⟨(R u60 Z1431 60),Z5096,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2166,(R (R Z6314 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u120 Z2871 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,Z7777,(R u1 Z42 1)⟩,⟨Z925,Z4336,Z925,Z925⟩,⟨Z1725,Z5317,Z1725,Z1725⟩,⟨Z2283,Z6849,Z2283,Z2283⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R u93 Z1076 93),(R Z4591 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5488,Z1849,Z1849⟩,⟨(R (R Z2461 u16 16) u64 64),Z7059,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u90 Z488 90),Z3821,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1344 90),Z4991,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1994,Z5986,Z1994,Z1994⟩,⟨(R u113 Z2613 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z601,Z4147,Z601,Z601⟩,⟨(R u29 Z1471 29),(R Z5140 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2186,Z6378,Z2186,Z2186⟩,⟨(R u113 Z2934 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,(R Z7831 u64 64),(R u1 Z90 1)⟩,⟨Z980,Z4386,Z980,Z980⟩,⟨Z1760,(R Z5355 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2314 109),Z6895,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3683,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1131,Z4651,Z1131,Z1131⟩,⟨Z1866,Z5542,Z1866,Z1866⟩,⟨(R u49 Z2505 49),Z7098,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z519,Z3877,Z519,Z519⟩,⟨Z1368,Z5023,Z1368,Z1368⟩,⟨(R u8 Z2045 8),Z6074,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u49 Z2688 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4170,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2217,(R Z6566 u64 64),Z2217,Z2217⟩,⟨(R u127 Z3044 127),Z7494,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z4486,Z998,Z998⟩,⟨(R Z1813 u103 103),(R Z5392 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z347 u72 72),Z3733,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1186,Z4922,Z1186,Z1186⟩,⟨Z1934,(R Z5655 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2523 49),Z7138,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z548,Z4073,Z548,Z548⟩,⟨Z1404,Z5073,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2785 u126 126),(R (R Z7436 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z745 u16 16),Z4216,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z5217,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2239,Z6724,Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7617 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3300 127),Z7742,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5263,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2260,(R (R Z6787 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z191,Z3613,Z191,Z191⟩,⟨Z1031,Z4534,Z1031,Z1031⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7008 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z4958 u103 103),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1969,(R Z5726 u103 103),Z1969,Z1969⟩,⟨Z2575,(R (R Z7197 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z575,Z4123,Z575,Z575⟩,⟨(R u90 Z1440 90),Z5105,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2174,(R (R Z6326 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u120 Z2878 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7797,(R u65 Z62 65)⟩,⟨Z932,Z4343,Z932,Z932⟩,⟨Z1736,Z5322,Z1736,Z1736⟩,⟨(R Z2291 u124 124),Z6857,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u8 Z261 8),Z3651,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1088 93),Z4596,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨Z2472,(R (R Z7069 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,⟨(R u90 Z1349 90),Z4995,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2000,Z6006,Z2000,Z2000⟩,⟨(R u113 Z2617 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z611,Z4154,Z611,Z611⟩,⟨(R u93 Z1484 93),(R Z5149 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2197,Z6414,Z2197,Z2197⟩,⟨(R u62 Z2952 62),(R (R Z7474 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R Z7842 u64 64),(R u1 Z100 1)⟩,⟨Z985,(R Z4391 u103 103),Z985,Z985⟩,⟨Z1765,Z5364,Z1765,Z1765⟩,⟨(R u109 Z2319 109),Z6907,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z298,Z3707,Z298,Z298⟩,⟨(R Z1142 u88 88),Z4675,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,(R Z5551 u103 103),Z1870,Z1870⟩,⟨(R u113 Z2509 113),Z7119,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z528,Z3899,Z528,Z528⟩,⟨Z1380,Z5036,Z1380,Z1380⟩,⟨(R u120 Z2070 120),(R Z6098 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2731 u125 125),(R (R Z7409 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z692 u16 16),Z4195,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5200 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2222,Z6582,Z2222,Z2222⟩,⟨(R u60 Z3056 60),Z7524,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨(R u24 Z1002 24),Z4494,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,Z5422,Z1818,Z1818⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3739,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1192,Z4928,Z1192,Z1192⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R u49 Z2528 49),Z7146,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z555,Z4079,Z555,Z555⟩,⟨Z1409,Z5078,Z1409,Z1409⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7440 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z750,(R Z4223 u103 103),Z750,Z750⟩,⟨(R u93 Z1581 93),Z5226,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2243,Z6737,Z2243,Z2243⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7698,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3244 127),Z7716,(R u1 Z16 1)⟩,⟨(R Z773 u80 80),Z4231,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5247,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u60 Z2248 60),Z6744,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z161,Z3503,Z161,Z161⟩,⟨(R u24 Z1007 24),Z4518,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1823,Z5443,Z1823,Z1823⟩,⟨(R u109 Z2362 109),Z6964,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3760,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1198 u88 88),Z4940,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1950,(R Z5682 u103 103),Z1950,Z1950⟩,⟨(R u113 Z2549 113),Z7155,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z560,Z4088,Z560,Z560⟩,⟨Z1418,Z5088,Z1418,Z1418⟩,⟨Z2157,(R (R Z6294 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u120 Z2820 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7751,(R u65 Z34 65)⟩,⟨(R Z907 u26 26),Z4327,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2270,Z6833,Z2270,Z2270⟩⟩,⟨⟨Z218,Z3619,Z218,Z218⟩,⟨Z1039,(R Z4559 u103 103),Z1039,Z1039⟩,⟨Z1840,(R Z5473 u103 103),Z1840,Z1840⟩,⟨Z2435,Z7019,Z2435,Z2435⟩⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4968,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z1974,(R Z5753 u103 103),Z1974,Z1974⟩,⟨(R u49 Z2588 49),Z7238,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4134,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1447,Z5110,Z1447,Z1447⟩,⟨Z2179,(R (R Z6342 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7462 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z7819,(R u65 Z67 65)⟩,⟨Z960,Z4351,Z960,Z960⟩,⟨Z1752,(R Z5332 u103 103),Z1752,Z1752⟩,⟨(R u45 Z2298 45),(R Z6868 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z281,Z3671,Z281,Z281⟩,⟨(R u24 Z1106 24),(R Z4621 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1859,Z5527,Z1859,Z1859⟩,⟨(R Z2483 u80 80),(R (R Z7075 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u90 Z502 90),Z3864,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1354 90),Z5005,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2031,(R (R Z6042 u16 16) u80 80),Z2031,Z2031⟩,⟨(R u120 Z2660 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4160 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z5159,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2209,Z6510,Z2209,Z2209⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z4398,Z991,Z991⟩,⟨Z1783,(R Z5374 u103 103),Z1783,Z1783⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6933 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z309 8),Z3716,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1147 u88 88),Z4909,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5560 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2514 113),Z7128,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,⟨Z1388,Z5061,Z1388,Z1388⟩,⟨(R u45 Z2095 45),Z6118,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2757 u56 56),(R (R Z7415 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z715,Z4207,Z715,Z715⟩,⟨(R u93 (R u90 Z1531 90) 93),Z5210,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨Z2230,Z6674,Z2230,Z2230⟩,⟨(R u60 Z3067 60),(R Z7551 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3258 u125 125) 127),Z7730,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4258,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5252,Z1606,Z1606⟩,⟨(R u60 Z2252 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z177,Z3560,Z177,Z177⟩,⟨Z1018,(R Z4522 u103 103),Z1018,Z1018⟩,⟨Z1827,Z5447,Z1827,Z1827⟩,⟨(R u45 Z2383 45),Z6985,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3764,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4945,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R u113 Z2553 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,⟨(R u60 Z1422 60),Z5093,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2162,(R (R Z6309 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u120 Z2867 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7770,(R u1 Z39 1)⟩,⟨Z922,Z4332,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5313,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2277,Z6842,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1056 29),Z4567,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1846,(R Z5481 u103 103),Z1846,Z1846⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7038 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z483 u26 26),Z3817,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1336 90),Z4972,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1983,Z5954,Z1983,Z1983⟩,⟨(R u113 Z2604 113),Z7258,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,⟨Z1456,Z5133,Z1456,Z1456⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨(R u113 Z2921 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z7826 u64 64),(R u65 Z71 65)⟩,⟨Z970,Z4379,Z970,Z970⟩,⟨Z1756,Z5352,Z1756,Z1756⟩,⟨(R u45 Z2306 45),Z6891,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z291,Z3677,Z291,Z291⟩,⟨Z1114,(R Z4627 u103 103),Z1114,Z1114⟩,⟨Z1863,Z5535,Z1863,Z1863⟩,⟨(R Z2487 u80 80),(R (R Z7080 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,⟨(R u90 Z1358 90),Z5016,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u8 Z2037 8),Z6062,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2673 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4166,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5172,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2213,Z6542,Z2213,Z2213⟩,⟨(R u127 Z3038 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z995 24),Z4479,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1799,Z5384,Z1799,Z1799⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6938 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z320,Z3722,Z320,Z320⟩,⟨(R u24 Z1155 24),Z4915,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨(R u113 Z2519 113),Z7134,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z545,Z4063,Z545,Z545⟩,⟨Z1395,Z5066,Z1395,Z1395⟩,⟨(R u109 Z2115 109),Z6142,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2772 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4211,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5214 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2236,(R (R Z6716 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),Z7613,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3263 u125 125) 127),Z7735,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4272,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5260 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2257,(R (R Z6784 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨(R Z188 u72 72),Z3589,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1025,Z4528,Z1025,Z1025⟩,⟨Z1831,Z5455,Z1831,Z1831⟩,⟨(R u45 Z2395 45),Z6996,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3771,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1212 24),Z4954,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1963,Z5719,Z1963,Z1963⟩,⟨(R u113 Z2557 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z569,Z4103,Z569,Z569⟩,⟨(R u60 Z1432 60),Z5097,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2170,(R (R Z6318 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u120 Z2872 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,Z7779,(R u1 Z43 1)⟩,⟨(R u90 Z926 90),(R Z4338 u103 103),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1733,Z5318,Z1733,Z1733⟩,⟨Z2286,Z6850,Z2286,Z2286⟩⟩,⟨⟨(R u8 Z249 8),Z3644,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1077 93),(R Z4592 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5489,Z1850,Z1850⟩,⟨Z2466,Z7060,Z2466,Z2466⟩⟩,⟨⟨(R u90 Z491 90),Z3823,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1345 90),Z4992,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1996,Z5990,Z1996,Z1996⟩,⟨(R u113 Z2614 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,⟨(R u29 Z1473 29),Z5141,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2187,Z6382,Z2187,Z2187⟩,⟨(R Z2942 u125 125),(R (R Z7471 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R Z7832 u64 64),(R u1 Z91 1)⟩,⟨Z981,Z4387,Z981,Z981⟩,⟨Z1761,Z5357,Z1761,Z1761⟩,⟨(R u109 Z2315 109),Z6896,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3684,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1139,Z4652,Z1139,Z1139⟩,⟨Z1867,(R Z5543 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2506 113),Z7099,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z521,Z3878,Z521,Z521⟩,⟨Z1370,Z5024,Z1370,Z1370⟩,⟨(R u8 Z2048 8),Z6078,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2708 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4171,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5197,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2218,Z6570,Z2218,Z2218⟩,⟨(R Z3049 u124 124),Z7495,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z4487,Z999,Z999⟩,⟨(R Z1814 u103 103),Z5419,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2336 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3735,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1187,Z4923,Z1187,Z1187⟩,⟨Z1936,Z5656,Z1936,Z1936⟩,⟨(R u49 Z2524 49),Z7139,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z550,Z4074,Z550,Z550⟩,⟨Z1406,Z5074,Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R Z6165 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R (R Z7437 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z746 u16 16),Z4219,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5223,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2240,(R Z6730 u64 64),Z2240,Z2240⟩,⟨(R u62 Z3176 62),Z7688,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u120 Z3310 120),(R Z7747 u64 64),(R u65 Z29 65)⟩,⟨Z883,Z4316,Z883,Z883⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨(R u60 Z2261 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z192 u72 72),Z3614,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1035,Z4535,Z1035,Z1035⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R u109 Z2412 109),(R Z7015 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z4959,Z1254,Z1254⟩,⟨Z1970,(R Z5727 u103 103),Z1970,Z1970⟩,⟨(R u49 Z2576 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z579,Z4124,Z579,Z579⟩,⟨(R u90 Z1441 90),Z5106,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2175,(R (R Z6330 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u120 Z2880 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7799,(R u65 Z63 65)⟩,⟨Z936,Z4344,Z936,Z936⟩,⟨Z1737,Z5328,Z1737,Z1737⟩,⟨(R Z2292 u124 124),(R Z6862 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u8 Z262 8),Z3652,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1091,Z4599,Z1091,Z1091⟩,⟨Z1855,Z5523,Z1855,Z1855⟩,⟨Z2473,(R (R Z7071 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u90 Z497 90),Z3854,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1350 90),Z4997,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2001,Z6010,Z2001,Z2001⟩,⟨Z2628,(R (R Z7299 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z612 u80 80),Z4155,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),Z5151,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7475 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,(R Z7852 u64 64),(R u1 Z101 1)⟩,⟨Z986,(R Z4392 u103 103),Z986,Z986⟩,⟨Z1770,(R Z5365 u103 103),Z1770,Z1770⟩,⟨(R u109 Z2321 109),(R Z6916 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3708,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1143 u88 88),Z4904,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨(R u113 Z2510 113),Z7120,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z530,Z3907,Z530,Z530⟩,⟨Z1382,Z5037,Z1382,Z1382⟩,⟨(R u120 Z2073 120),Z6102,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2734,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z693 u16 16),Z4196,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5201,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2223,Z6586,Z2223,Z2223⟩,⟨(R u60 Z3060 60),Z7532,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3496,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1003,Z4496,Z1003,Z1003⟩,⟨Z1819,(R Z5423 u103 103),Z1819,Z1819⟩,⟨(R u109 Z2356 109),Z6952,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3741,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1193,(R Z4929 u103 103),Z1193,Z1193⟩,⟨Z1946,(R Z5672 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2529 49),(R Z7151 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z556,Z4080,Z556,Z556⟩,⟨Z1410,Z5079,Z1410,Z1410⟩,⟨Z2150,Z6194,Z2150,Z2150⟩,⟨(R Z2810 u56 56),(R (R Z7442 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z767,(R Z4224 u103 103),Z767,Z767⟩,⟨(R u93 Z1582 93),(R Z5227 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2244,Z6738,Z2244,Z2244⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7699,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35952 ok35952)
