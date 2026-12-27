import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40173 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244303) (lf 6789068429939049660430) (lf 548869)) (node (lf 1008911880251736208) (lf 954858784151855150) (lf 127557845188696) (lf 1008911880251736208)) (node (lf 499755) (lf 7822176178857304195102) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 9298122895628379537484) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499205) (lf 3375425) (lf 7969822183543728963604) (lf 110510650499205)) (node (lf 57727112224777) (lf 131954817695811) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 7527082322370501181480) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1071941933532561430) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3473789) (lf 1062931982679932950) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 7527028265980833103888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 8265105209906579554348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 639585919246123016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 134151559610406) (lf 100615985488007)) (node (lf 1499191) (lf 7822131141761518780444) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1080987067951611956) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 1044909887320621064) (lf 974965) (lf 974965)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 9076536752677232869390) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 963869287243235380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 855787295240175770) (lf 7084360459103108497438) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054815) (lf 85221278351368) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 9002983966861419020308) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 963886879429279828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503909063) (lf 1080973873006575656) (lf 15503909063) (lf 15503909063)) (node (lf 13282128667113555558440) (lf 11141341222) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035244958226898321416) (lf 864780748316999696) (lf 9076545771971115532324) (lf 10035244958226898321416)) (node (lf 26941189333009) (lf 7527055287578597376016) (lf 26941189333009) (lf 26941189333009)) (node (lf 1513254010118275088) (lf 7527136368864564609070) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16040943791) (lf 6789077433839769534472) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825377289) (lf 1008893184392585246) (lf 13288128560) (lf 3825377289)) (node (lf 105015777091735) (lf 7822194192156302082076) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 7896125297933001785398) (lf 5973401685) (lf 5973401685)) (node (lf 860217) (lf 666609716033650700) (lf 860217) (lf 860217)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 118756785979406) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 1008906383028650038) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058221) (lf 8265006123018195828766) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1062934733606715404) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3473751) (lf 747680006884605974) (lf 112709673787525)) (node (lf 24741897609229) (lf 131956429054048) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532535098123534344) (lf 7527055302971760164908) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040960235) (lf 1071957876786708536) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 1134986279256612880) (lf 11006509092) (lf 14161207443)) (node (lf 16308953267) (lf 7379562399781945344016) (lf 16308953267) (lf 16308953267)) (node (lf 12544200349672429731860) (lf 8265096203806836424750) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577880275) (lf 747672308155727880) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478020865789331144716) (lf 131952670957608) (lf 108863999754296) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 7379517370382741323804) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1080973874617188416) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139544861982818492) (lf 7305649320498383061004) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 738671705970737172) (lf 13355835527)) (node (lf 1384489) (lf 963875879145463872) (lf 1384489) (lf 1384489)) (node (lf 1581247) (lf 1080981568916996126) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 81372115238932) (lf 7852630117) (lf 7852630117))) (node (node (lf 25839664226311) (lf 3309929) (lf 7969822184643240591382) (lf 25839664226311)) (node (lf 846771849111306380) (lf 7895909104260166680592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 7822284272944942678060) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 1071975468972752984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136348821) (lf 918823944650850332) (lf 91264834207782) (lf 117110136348821)) (node (lf 134702322573477) (lf 7896161305839299887120) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716052) (lf 1080969475765305396) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 134705544077493) (lf 828737103596027912) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095703) (lf 963864889196724268) (lf 8707836081472738623544) (lf 12819095703)) (node (lf 4362543145) (lf 9298059818845317169180) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608356753915930) (lf 1135039060378615872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 828739302619283468) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 675618012652552206) (lf 1204357)) (node (lf 319523) (lf 1008901980485607470) (lf 135254426697816) (lf 319523)) (node (lf 417835) (lf 9297915704756752678942) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 8265105231896812109908) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3522881) (lf 108861583835156) (lf 900799099506311300)) (node (lf 57728185999369) (lf 954875282128011340) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 9297969753449839362088) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 828752501791981604) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 734172510832263184) (lf 8781623039076013375510) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 6420241635954756255760) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 1135039059036438572) (lf 13624729743) (lf 13624729743)) (node (lf 201218077802542) (lf 6124985639985762959368) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 819742003734659206) (lf 810737553727979550) (lf 1071947978161913894) (lf 819742003734659206)) (node (lf 65424767508503) (lf 9297870667660967264284) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 7527136373262611120182) (lf 118211661586583) (lf 118211661586583)) (node (lf 974953) (lf 9002983960264349253640) (lf 974953) (lf 974953)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 9529851918) (lf 2483101701)) (node (lf 125905692598437) (lf 131953476263988) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575901) (lf 9297969747952281223198) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 698136016963354636) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3211601) (lf 6789140491931134230550) (lf 42333143965709)) (node (lf 1044936279962468488) (lf 1008922877850550356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 9298077839840896450600) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1044926383417786406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035389090457605734408) (lf 954852740864573456) (lf 972867685371478052) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 9297942718657935556624) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 1958063) (lf 7969669054559328321544) (lf 1958063) (lf 1958063))) (node (node (lf 1261056277933637652) (lf 131954482855966) (lf 15838576688) (lf 1261056277933637652)) (node (lf 135802102669463) (lf 9297933718055750565916) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 8265096208204882935862) (lf 5973401673) (lf 5973401673)) (node (lf 1007731) (lf 9076464693983683182604) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1543626759) (lf 3424553) (lf 972855590743834638) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 131954483052598) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091053) (lf 7822320294045380313118) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 85221681004558) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3391835) (lf 828744798566744086) (lf 95118293049477)) (node (lf 59926403915789) (lf 1135030259721961539) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 7084360466799689891884) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 14496522328) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 774708756574732316) (lf 130852890460196) (lf 29139004465171)) (node (lf 29140480991253) (lf 1080969473349386256) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262711230484) (lf 9298122879135705120814) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2007157) (lf 747672310303211528) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 810742501865848876) (lf 129754720993336) (lf 85837127663780156267462668)) (node (lf 35737953558569) (lf 9297978754052024352796) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 8265060184905422045248) (lf 123159866687688) (lf 123159866687688)) (node (lf 2015422) (lf 9076536751577721241612) (lf 2015422) (lf 2015422)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 8707601874500905631764) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 131954281570368) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 1135039058096914462) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 972858891627593748) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9002839852772854530070) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 7084261372214724771856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 7527172396562072010796) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 630578717843881992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087519248530) (lf 954848888547205148) (lf 1107976775717486630) (lf 954862087519248530)) (node (lf 101716973625493) (lf 1080981567977472016) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 8265042163909842763828) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 8781478916191355863048) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12953313437) (lf 1008913530458210348) (lf 118760544075846) (lf 12953313437)) (node (lf 106115288719541) (lf 9298077833243826683932) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 8265096218100487585864) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 9395896332) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 6125057700878335901710) (lf 1204359)) (node (lf 1400995) (lf 131954482987054) (lf 135255500439656) (lf 1400995)) (node (lf 1548459) (lf 8264916051025648255006) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1135039061720793172) (lf 16980353237) (lf 16980353237))) (node (node (lf 1138699) (lf 3227975) (lf 129752305074196) (lf 1138699)) (node (lf 128104447402149) (lf 1008918477656555596) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736542807803314182) (lf 8264961092519480180776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1044925283906158628) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 756694357259911184) (lf 747687701318516772) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 7379472327789397770256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13557612686) (lf 8264952088618760306734) (lf 13557612686) (lf 13557612686)) (node (lf 16175194343) (lf 7305577260705321746440) (lf 16175194343) (lf 16175194343))) (node (node (lf 963870386419851398) (lf 864777994370547742) (lf 891813885987192880) (lf 963870386419851398)) (node (lf 93694038668630720082395158) (lf 7822176177757792567324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 972895731106496662) (lf 1080969475899523126) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986683961) (lf 78074720927756) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1062927584633159694) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 1135006070465912884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107765) (lf 7822239229252087496734) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 747682759690207244) (lf 876645) (lf 876645))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 8560027923010472411158) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1135023665269669972) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 8265105207707556298792) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 108862053597232) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940489) (lf 1008895936393117712) (lf 1098968476816900132) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 7822230214356251344912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16309199059) (lf 8265042160611307880494) (lf 16309199059) (lf 16309199059)) (node (lf 132507124990184) (lf 9076473698983914684424) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 253979) (lf 783718705078321192) (lf 118753162035248) (lf 253979)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 9298122883533751631926) (lf 5973385289) (lf 5973385289)) (node (lf 8389501021) (lf 82472767504396) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 4764917767) (lf 3457325) (lf 1098956382189256718) (lf 4764917767)) (node (lf 127004935774343) (lf 900825483422752832) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592303) (lf 7896125284738862252062) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 972862741193359374) (lf 1925283) (lf 1925283))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 1044917583901753366) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 138554572824700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127556839325832) (lf 8264952087519248678956) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792233005) (lf 16375832692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704687637) (lf 810737553593761820) (lf 8560181053094384680996) (lf 5704687637)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 7084369478396991160372) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329169461) (lf 9127198728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414155484147122316) (lf 878307491996762156) (lf 8560181064089500958776) (lf 8117414155484147122316)) (node (lf 3825655849) (lf 7896071240443822080028) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931)) (node (lf 1024065) (lf 9395634188) (lf 1024065) (lf 1024065)))) (node (node (node (lf 2751602697) (lf 3473719) (lf 9932505108) (lf 2751602697)) (node (lf 31338833174537) (lf 1135012667535679552) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575921) (lf 8264916056523206393896) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3408249) (lf 118757322850326) (lf 96216999387271)) (node (lf 26941189349391) (lf 8264852992934283558928) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285802504266) (lf 9298059827641410191404) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127590573) (lf 7969624018563054534664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 1008892084880957468) (lf 7969822193439333613606) (lf 3691241495)) (node (lf 134702859460757) (lf 1135039057157390352) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 8265060178308352278580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 127552476479496) (lf 16577880279) (lf 16577880279))) (node (node (lf 15101075615) (lf 1135001672419401772) (lf 134153707094086) (lf 15101075615)) (node (lf 864792845495992488) (lf 1080981568782778396) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 1080981571735568456) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 134149814779916) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 7305649321597894688782) (lf 1335435)) (node (lf 29140078338053) (lf 864790095440904244) (lf 1098987168514834502) (lf 29140078338053)) (node (lf 1564827) (lf 7527055295275178770462) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1135039062526099552) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624254603) (lf 3424585) (lf 972858889278717972) (lf 13624254603)) (node (lf 101716168319113) (lf 131955086164035) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503794375) (lf 1080969474959999016) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1098968479434702884) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 783715955024183312) (lf 7969741127546529169444) (lf 26939175837705)) (node (lf 26941189365801) (lf 1080958478232944656) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 7527091332868290822190) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 8707529810309797806088) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972877333) (lf 954852741804097566) (lf 1062950674377408560) (lf 5972877333)) (node (lf 93696104730989123407757334) (lf 6715389547731715719196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 8265042165009354391606) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 6124985642184786214924) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 828740402130911246) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 954863187500105782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 7379562407478526738462) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 891797947766325260) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3539285) (lf 747680004737122326) (lf 95118293049483)) (node (lf 15772016811) (lf 131955757965398) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 1135039058768003112) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110232232) (lf 134150821412912) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 82814444134824463330082835) (lf 131951059558416) (lf 7969822192339821985828) (lf 82814444134824463330082835)) (node (lf 12282405043) (lf 7084369458605781860368) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 7896125293534955274286) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 90169080578056) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 918841537642201128) (lf 134148203872304) (lf 1269907)) (node (lf 9076626847213796245654) (lf 7527082315773431414812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794713) (lf 7527172407557188288576) (lf 794713) (lf 794713)) (node (lf 139104597410012) (lf 6125057699778824273932) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 675621313334919188) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 918841539252813888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228243487) (lf 8265096195010743402526) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1107970730014720014) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 1107967979624464406) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 6641530507245635469328) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 1071965573368102982) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525670547) (lf 864780749122306076) (lf 9076770951952484466724) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 7822338300747308433424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990910679573217428) (lf 7379562419573154644020) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 134706483601589) (lf 1062924286098276360) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 918828887084392492) (lf 1044936275599687736) (lf 10551960982613777399830)) (node (lf 4362543157) (lf 7822320292945868685340) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 1080981571198697536) (lf 1007711) (lf 1007711)) (node (lf 3187075) (lf 1098955282677366796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454791) (lf 3391803) (lf 1098959680723877908) (lf 92918464454791)) (node (lf 26940786647049) (lf 963880277192015907) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559225) (lf 8264925063722461151272) (lf 12953559225) (lf 12953559225)) (node (lf 7986815079) (lf 891797948437413910) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745239183) (lf 3219847) (lf 891795194960723990) (lf 11745239183)) (node (lf 61026184060943) (lf 6420223621556246741008) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 1080976072298299436) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 5460875831733246869512) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 131954482839580) (lf 11140726822) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 6715326497336932417564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1080980470881746996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 135249057988616) (lf 16577781943) (lf 16577781943))) (node (node (lf 15101075601) (lf 900815593925050414) (lf 15838576720) (lf 15101075601)) (node (lf 105565532897448) (lf 1135039057962696732) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321693) (lf 8265096220299510841420) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 1098955282677628940) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 81373390077966) (lf 77978150488493595035746308)) (node (lf 123158188507280) (lf 963865988708352046) (lf 129756868477016) (lf 123158188507280)) (node (lf 516147) (lf 7895963155152276619294) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1080987069562224716) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111941) (lf 3408193) (lf 8707691946493453205524) (lf 110512261111941)) (node (lf 31339370061833) (lf 131954818703432) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 7822230227550390878248) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1098963531296833558) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 3506557) (lf 1071939182068891670) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 8264898028930557345808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 1080981569856520236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 7969633025762309292040) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 774706001822973982) (lf 135251071254566) (lf 118208171532423)) (node (lf 31339772796967) (lf 7895918118056491204636) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 9298167918430513791028) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913385) (lf 1098953083654373384) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1089541) (lf 3440925) (lf 747675606690611214) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 7379508364282998194206) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 10402988040) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3457357) (lf 9003074038853966594068) (lf 1155085)) (node (lf 1044936279962468516) (lf 963886874261880899) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430036103) (lf 9298059825442386935848) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 891803996086911014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389073414974177288) (lf 864770297789153296) (lf 828752495148138532) (lf 10035389073414974177288)) (node (lf 35737416622097) (lf 7895990169053459496976) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513262256791060496) (lf 7896071250339426730030) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1958119) (lf 82472499068936) (lf 1958119) (lf 1958119))) (node (node (lf 5972860937) (lf 1008913529518686238) (lf 655408) (lf 5972860937)) (node (lf 135802505339063) (lf 7895981168451274506268) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 8265060179407863906358) (lf 6510288983) (lf 6510288983)) (node (lf 729145) (lf 7969660049559096819724) (lf 729145) (lf 729145)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 127552879132686) (lf 1543577607)) (node (lf 88859811120685952419553314) (lf 1008906378532118582) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12685058205) (lf 1080969474288910366) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1071941932861472780) (lf 1876131) (lf 1876131))) (node (node (lf 95118293082253) (lf 3490135) (lf 8707610882799672016918) (lf 95118293082253)) (node (lf 26941055082509) (lf 131956428505155) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 8264925065921484406828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 13288824902) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 734173611149213724) (lf 118758262374436) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 7527136352371890192400) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 1080980470479093806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 1134999476013858856) (lf 12348686392) (lf 10478164980977407000588)) (node (lf 31339772813353) (lf 7896026204447548293148) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 9298059838636526469184) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577847487) (lf 7969732107153134878732) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 90169885884436) (lf 11208417415)) (node (lf 26940786663461) (lf 1008911880586788928) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292335) (lf 9298122870339612098590) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 10403086356) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3342697) (lf 8560117995003019984918) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 1080949682139791376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 8265006130714777223212) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 5239505895649074839560) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283269) (lf 918820090991370268) (lf 972868784883105830) (lf 117110136283269)) (node (lf 103916265447589) (lf 1080980468465827856) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9298023803242437673012) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 7969822176946659196936) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12819095695) (lf 963864884029186092) (lf 9002983986652628320312) (lf 12819095695)) (node (lf 4362543145) (lf 7822338307344378200092) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 7822338331533634011208) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 7969822179145682452492) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 82472901722126) (lf 1335429)) (node (lf 417827) (lf 1008913530592428078) (lf 129757942218856) (lf 417827)) (node (lf 94905178124558540946620442) (lf 7379472335485979164702) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 1080981572540874836) (lf 16980386013) (lf 16980386013))) (node (node (lf 900812293645844612) (lf 3547567) (lf 9932767252) (lf 900812293645844612)) (node (lf 89464347826477860678565896) (lf 954875276826345539) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 56630687899719) (lf 7084369471799921393704) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 11007123492) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 702640711203520528) (lf 9076770944255903072278) (lf 1187857)) (node (lf 131404458746023) (lf 6641602564839673528336) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 7084360467899201519662) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 666607514862911496) (lf 16175194347) (lf 16175194347))) (node (node (lf 963857191810515078) (lf 819744752982736926) (lf 8560262118987189125158) (lf 963857191810515078)) (node (lf 30239992635415) (lf 6346436651858344083484) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 7822284278442500816950) (lf 135804116164759) (lf 135804116164759)) (node (lf 974937) (lf 9003056017858387312648) (lf 974937) (lf 974937)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 78070694674446) (lf 1409392645)) (node (lf 125906229469349) (lf 131953475477556) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389140541) (lf 7084369466302363254814) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 698139315498287116) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217707533) (lf 3244369) (lf 90170020102166) (lf 42334217707533)) (node (lf 1044936279962452104) (lf 131955623747668) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852103) (lf 8265096200508301541416) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388457) (lf 1071947981182058534) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724190736521) (lf 954842291477438480) (lf 1044925280483147812) (lf 79724190736521)) (node (lf 35737416572945) (lf 7084360451406527102992) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839167571) (lf 7527172397661583638574) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8559964864919107715080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933637640) (lf 1134996726899245086) (lf 16375513136) (lf 1261056277933637640)) (node (lf 100617327796375) (lf 6715398554930970476572) (lf 100617327796375) (lf 100617327796375)) (node (lf 729175) (lf 1080980471015964726) (lf 729175) (lf 729175)) (node (lf 1007723) (lf 6051207673089068548108) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 1044913185855504398) (lf 2617368583)) (node (lf 100617059377319) (lf 1135007172595253302) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091037) (lf 1080973872335487006) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 10403037198) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 3440987) (lf 10066722838) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 1135030264486920288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906121) (lf 7379508371979579588652) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469458493610) (lf 15570526312) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1946329093) (lf 774704902311346204) (lf 134151425392676) (lf 1946329093)) (node (lf 64324987412517) (lf 9298023783451228373008) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 1080987067548958766) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566549) (lf 8560036922513145774088) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537312397) (lf 819749701120606252) (lf 134152767569976) (lf 10537312397)) (node (lf 4362543159) (lf 7379562406379015110684) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671304) (lf 1080976073640476736) (lf 123159866671304) (lf 123159866671304)) (node (lf 1949886) (lf 747674507178983436) (lf 1949886) (lf 1949886)))) (node (node (node (lf 1122313) (lf 3359031) (lf 91269397528596) (lf 1122313)) (node (lf 31339370061863) (lf 131954280783936) (lf 31339370061863) (lf 31339370061863)) (node (lf 1564847) (lf 6420241649148895789096) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879765196806) (lf 3178869) (lf 9076626829067826954262) (lf 9961448981879765196806)) (node (lf 1062952877763625100) (lf 7379409277394614468624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59929625501773) (lf 7822320301741961707564) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104396091565) (lf 6789032397843495747592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 963859940924637212) (lf 101166210285606) (lf 954862087049461892)) (node (lf 134702591025317) (lf 9298122862643030704144) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907527) (lf 1080973873811882036) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135041811574325428) (lf 108860778528776) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15100797085) (lf 131952939393068) (lf 127556637229126) (lf 15100797085)) (node (lf 101717107974313) (lf 8265096193911231774748) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 1080980472223924296) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 118756651761676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 738668407435853838) (lf 1335431)) (node (lf 1466531) (lf 1135002774548742190) (lf 134156257230956) (lf 1466531)) (node (lf 1548443) (lf 1080958479172468766) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1080987070233313366) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3293511) (lf 134150351650836) (lf 1006739467)) (node (lf 101716168335497) (lf 1008918473160097859) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 1080963977401778216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1044925281758674980) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 878294295977984016) (lf 6789149506826970382372) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 7527046280379342618640) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15973564558) (lf 1080962878292787246) (lf 15973564558) (lf 15973564558)) (node (lf 16175194343) (lf 666607517010395144) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 900806791725080606) (lf 101160438923312) (lf 7896026205551422750854)) (node (lf 93696104730989123407855654) (lf 8264898035527627112476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270019068054) (lf 9298023804341949300790) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958569) (lf 639588118269378572) (lf 958569) (lf 958569)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1098956382188994574) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 8264961087021922041886) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 85221546786828) (lf 876647) (lf 876647))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 8707601875600417259542) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 1135023662652096579) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 1080981569588084776) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461608) (lf 10402529328) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 79724123619464) (lf 1008885487811190800) (lf 1107975676205858852) (lf 79724123619464)) (node (lf 11215908654132547092496) (lf 7896017190651223769104) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14295916691) (lf 1080973873409228846) (lf 14295916691) (lf 14295916691)) (node (lf 16175186156) (lf 6125057697579801018376) (lf 16175186156) (lf 16175186156))) (node (node (lf 221203) (lf 810740302842593320) (lf 127550328799280) (lf 221203)) (node (lf 7010591510958326464662) (lf 1080959578549895196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1080987068085829686) (lf 5973385289) (lf 5973385289)) (node (lf 114852565098911132447113276) (lf 7969669056758351577100) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 6051207677487115059220) (lf 4765048839)) (node (lf 100617059360903) (lf 900827140743299136) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 8265060166213724373022) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 1044920335231418382) (lf 1990851) (lf 1990851))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 1062931982679670806) (lf 7526974222789667537028)) (node (lf 90673421238059478307602444) (lf 6198808649475800924176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874296258696) (lf 1080962878158569516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429720636300764741676) (lf 16510050422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801187861) (lf 810733699330375708) (lf 8707755005684329529380) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 8265042144118633463824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 7379517383576880857140) (lf 121510599237781) (lf 121510599237781)) (node (lf 112434676543674628493180980) (lf 74772159791112) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1302559) (lf 900814494413422636) (lf 8781541992974418231352) (lf 1302559)) (node (lf 466999) (lf 8265006121918684200988) (lf 466999) (lf 466999)) (node (lf 1007709) (lf 1080980471687053376) (lf 1007709) (lf 1007709)) (node (lf 8389402689) (lf 891789696731316236) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4899086345) (lf 3506487) (lf 81369229557780) (lf 4899086345)) (node (lf 57728185999399) (lf 1135014321366990912) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362543153) (lf 1080958479843557416) (lf 4362543153) (lf 4362543153)) (node (lf 1099008067021611172) (lf 85222217875478) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9731956871) (lf 3424633) (lf 127553416003606) (lf 9731956871)) (node (lf 26941189316623) (lf 1080950781651435536) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 7822338316140471222316) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130307497500845) (lf 8559919828922833928200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 8560118003799113007142) (lf 5838725143)) (node (lf 134702322458773) (lf 6346391615862070296604) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1080976072835170356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 12953297041) (lf 819750800632234030) (lf 135253218738246) (lf 12953297041)) (node (lf 864792845495992488) (lf 9298122869240100470812) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 9298122893429356281928) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 8707754992490189996044) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 7969732108252646506510) (lf 1597579)) (node (lf 55528894341157) (lf 900818886352986164) (lf 1044953867785797712) (lf 55528894341157)) (node (lf 1466539) (lf 7822203200455068467230) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 698134917183275016) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 11476787339) (lf 3457353) (lf 1044916484390387732) (lf 11476787339)) (node (lf 128105521160357) (lf 131955087138892) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512007) (lf 9298023796645367906344) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1107975678689460260) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 783705504496336912) (lf 8560036937906308562980) (lf 44531361882121)) (node (lf 35737416622125) (lf 9297933711458680799248) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 8264961095818015064110) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825393673) (lf 954849988058832926) (lf 1071957873766367280) (lf 3825393673)) (node (lf 101717107957927) (lf 7084324429206577840156) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1080973873946099766) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597305) (lf 666609713886167052) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 7969822180245194080270) (lf 11074183301)) (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 85221547048972) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3359063) (lf 6789149499130388987926) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 131955757334595) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 6715398563727063498796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 12349300792) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10134659219) (lf 131954482741264) (lf 8560118002699601379364) (lf 10134659219)) (node (lf 12148170899) (lf 7379517363785671557136) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 8265060175009817395246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 963862690173468712) (lf 1044953867785797680) (lf 1269899)) (node (lf 9076653869361651826838) (lf 8264952078723155656732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729161) (lf 7822320312737077985344) (lf 729161) (lf 729161)) (node (lf 139104597409980) (lf 738667307924226060) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 7969669061156398088212) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 954868685058244672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575607) (lf 1080980469405351966) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 675621316220600340) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582788) (lf 3309923) (lf 101165136543766) (lf 7527046286980976582788)) (node (lf 103915460010125) (lf 7379400270195359711248) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 1080963977670213676) (lf 1679563) (lf 1679563)) (node (lf 132507057873069) (lf 1098987171132375110) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 864776894858919964) (lf 9076843009546522525732) (lf 117110136283283)) (node (lf 101716973740197) (lf 7896125277042280857616) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 7822284277342989189172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1098953083654111240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 918841537910636588) (lf 1062950674377605176) (lf 10551960982613777399822)) (node (lf 3825639465) (lf 7896107269240841109532) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 9298122889031309770816) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 1107962482066325516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499207) (lf 3440955) (lf 101165002326036) (lf 110510650499207)) (node (lf 57727649128485) (lf 963880277192015939) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115624304824) (lf 1080959579355201576) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 972862741730230294) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3391869) (lf 8560181045397803286550) (lf 96217938911371)) (node (lf 25841409253391) (lf 6715371526736136437776) (lf 25841409253391) (lf 25841409253391)) (node (lf 129757137707210) (lf 9298077842039919706156) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 5534662808028219293704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 1134996726765027356) (lf 118758396592166) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 7084261378811794538524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 8265105214304626065460) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 891787498379329544) (lf 16577650871) (lf 16577650871))) (node (node (lf 105563720745104) (lf 900815587818102830) (lf 15972810832) (lf 105563720745104)) (node (lf 105565532881064) (lf 6641584558137745408030) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241820749) (lf 1080980472492359756) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 8707836057283482812428) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 1106053) (lf 3326223) (lf 666610815545278478) (lf 1106053)) (node (lf 123158188490896) (lf 963865983540813870) (lf 130856380121176) (lf 123158188490896)) (node (lf 516139) (lf 8264898036627138740254) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 9298167931624653324364) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261177481) (lf 3440961) (lf 8781478922788425629716) (lf 110512261177481)) (node (lf 57728186064937) (lf 1135017068199903304) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3539325) (lf 8560262110191096102934) (lf 11745222791)) (node (lf 91277957943849737030778894) (lf 1080956279209656336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 129757137707148) (lf 1080987067414741036) (lf 129757137707148) (lf 129757137707148)) (node (lf 1648378493627318318) (lf 5534689829625983565832) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 8560181054193896308774) (lf 118209782210711)) (node (lf 31339772698647) (lf 8264852999531353325596) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1135039059573309492) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913369) (lf 1107960283043332104) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 872488965) (lf 3473693) (lf 747675608838094862) (lf 872488965)) (node (lf 99517413531813) (lf 1008905279020490804) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575925) (lf 7822230222052832739358) (lf 4362575925) (lf 4362575925)) (node (lf 6510338129) (lf 85221278613512) (lf 6510338129) (lf 6510338129))) (node (node (lf 42333143932939) (lf 3539277) (lf 6125057705276382412822) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 1008922875703066708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 8265060171711282511912) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 91269867634726) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389090457605750796) (lf 878307490117713936) (lf 11006246948) (lf 10035389090457605750796)) (node (lf 35737416605737) (lf 8264925050528321617936) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791027728) (lf 8265006131814288850990) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16040911023) (lf 7305586267904576503816) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155861) (lf 131952335372318) (lf 14496235568) (lf 5973155861)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1080976072969388086) (lf 6510288983) (lf 6510288983)) (node (lf 13872483031964266987576) (lf 8707529812508821061644) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 129751902421006) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 1008913531129298998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091061) (lf 9298023791147809767454) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 698140415144149006) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3539287) (lf 8781397859094644441110) (lf 112710479126669)) (node (lf 59926672416805) (lf 131956429316192) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 1080959579623637036) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 1269840) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 711654507528044572) (lf 127554355527716) (lf 1220629)) (node (lf 8929043885775664726162) (lf 7896071233846752313360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308436063486623764) (lf 8265105211006091182126) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16309182643) (lf 91268592222216) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606868) (lf 1134999473396146216) (lf 118759604551736) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 8264961085922410414108) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 7822338327135587500096) (lf 123159866687700) (lf 123159866687700)) (node (lf 2015470) (lf 8560027917512914272268) (lf 2015470) (lf 2015470)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 31338833174565) (lf 1008911876090257472) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 1080987066475216926) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 891797948303196180) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 3244397) (lf 8707691947592964833302) (lf 81604190059559036492267526)) (node (lf 1062944631225090188) (lf 6346391609265000529936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 1080969475228434476) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 5460866824533992112136) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 1044926379994775590) (lf 810733704834072708)) (node (lf 103916265447573) (lf 9298113855443775946768) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 7527172400960118521908) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 8560117987306438590472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 855771350710796430) (lf 1008900885470511148) (lf 9003083065844430651448) (lf 855771350710796430)) (node (lf 532537) (lf 8265060165114212745244) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 1080976074177347656) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 8707691942095406694412) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 675618014800035854) (lf 1597573)) (node (lf 1351843) (lf 131953073610798) (lf 130857453863016) (lf 1351843)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 1080987070099095636) (lf 15101304989) (lf 15101304989))) (node (node (lf 900812294115631238) (lf 3162439) (lf 118757188632596) (lf 900812294115631238)) (node (lf 101716168335525) (lf 963882481382768716) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504451858498) (lf 7379517376979811090472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 891802896575283236) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 8707908120375079010326) (lf 9346855575561)) (node (lf 131403384938639) (lf 6715389541134645952528) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 7379508373079091216430) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 6789068426640514777096) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851410) (lf 819741998096760862) (lf 8707836071577133973542) (lf 963870386419851410)) (node (lf 34638307581975) (lf 6641584557038233780252) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 7896071254737473241142) (lf 135804116066455) (lf 135804116066455)) (node (lf 974905) (lf 9076842994153359736840) (lf 974905) (lf 974905)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 972855590743572494) (lf 2483134469)) (node (lf 99517413499013) (lf 131954483036212) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 7379517371482252951582) (lf 4094074925) (lf 4094074925)) (node (lf 15101296856) (lf 666609718919331852) (lf 15101296856) (lf 15101296856))) (node (node (lf 42333143932933) (lf 3342673) (lf 7305649325995941199894) (lf 42333143932933)) (node (lf 1400875) (lf 131955623100483) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 1080980470076440616) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 101165472088112) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956877) (lf 963859940119330832) (lf 1062939679261065252) (lf 9731956877)) (node (lf 91880723694654925561987088) (lf 7379508356586416799760) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 7822320302841473335342) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990184) (lf 8707538817509052563464) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056277933621256) (lf 1134993975838007326) (lf 1062958370958917680) (lf 1261056277933621256)) (node (lf 135801968418967) (lf 7379481341585722294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 8265105215404137693238) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 675616913140924428) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 1062927584633421838) (lf 4764852231)) (node (lf 127005338443943) (lf 900825483422728227) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 891797947900542990) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3318163) (lf 82468741185558) (lf 112711552835717)) (node (lf 90673421238059478307651620) (lf 138554572562556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557845983430) (lf 7527082324569524437036) (lf 127557845983430) (lf 127557845983430)) (node (lf 1941613) (lf 15838961772) (lf 1941613) (lf 1941613))) (node (node (lf 3557007381) (lf 783715955829489692) (lf 135250937036836) (lf 3557007381)) (node (lf 31339638464533) (lf 7527172381168909221904) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 9298167915131978907694) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 9002758780282980319240) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861589) (lf 864785697394393132) (lf 891813886658396216) (lf 12684861589)) (node (lf 4362543159) (lf 7527136358968959959068) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 9298077853035035983936) (lf 778333) (lf 778333)) (node (lf 16510730430) (lf 91268860657676) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4899020807) (lf 3408183) (lf 747678907372978196) (lf 4899020807)) (node (lf 26940786663433) (lf 131954483134528) (lf 26940786663433) (lf 26940786663433)) (node (lf 1564831) (lf 7084324435803647606824) (lf 1564831) (lf 1564831)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3252619) (lf 108861718052886) (lf 9731956875)) (node (lf 1433647) (lf 7526983229984559317008) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 7896107278036934131756) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057627309) (lf 76974940848136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248516) (lf 963856087936163868) (lf 7305739406784581795878) (lf 954862087519248516)) (node (lf 134702591025301) (lf 1080987065535692816) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 9298059832039456702516) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 9127460872) (lf 2023543) (lf 2023543))) (node (node (lf 12953313425) (lf 131952938606636) (lf 129755660517446) (lf 12953313425)) (node (lf 106115288719529) (lf 1080980469271134236) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 9298113886230101524552) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 127552744914956) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 6789140487533087719438) (lf 1597575)) (node (lf 1351717) (lf 1135002771931029550) (lf 135255768875116) (lf 1351717)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 9298167937122211463254) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3342663) (lf 891794095449096212) (lf 9597722763)) (node (lf 128105521160359) (lf 1008918479804039244) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504384708614) (lf 7822284270745919422504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1062939682415673380) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 774708755769425936) (lf 91270471270436) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 7822194185559232315408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15973531790) (lf 7084369475098456277038) (lf 15973531790) (lf 15973531790)) (node (lf 132507192058031) (lf 7969660047360073564168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675913) (lf 918823944785068062) (lf 972878680487821360) (lf 1543675913)) (node (lf 93696104730989123407855638) (lf 1080956280014962716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270018969750) (lf 7527172402059630149686) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 958553) (lf 5534689831825006821388) (lf 958553) (lf 958553)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 101164599672846) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 864791188510081078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389107757) (lf 1080963976730689566) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 828747552983023628) (lf 843843) (lf 843843))) (node (node (lf 95117487743115) (lf 3473749) (lf 8781388851895389683734) (lf 95117487743115)) (node (lf 15772000427) (lf 1008923970718318659) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1080987067146305576) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 118757658394672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 101166076067876) (lf 1204243)) (node (lf 1466419) (lf 1080962876279521296) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 9298059828740921819182) (lf 16309215443) (lf 16309215443)) (node (lf 16175186152) (lf 738665108900970504) (lf 16175186152) (lf 16175186152))) (node (node (lf 1286299) (lf 864783498371137576) (lf 129749620490288) (lf 1286299)) (node (lf 9076653869361651925158) (lf 7084360458003596869660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729173) (lf 9298167919530025418806) (lf 729173) (lf 729173)) (node (lf 139104664527069) (lf 8707538819708075819020) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 675621311187435540) (lf 9597689991)) (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 1080976071358775326) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1071941932995690510) (lf 1990819) (lf 1990819))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 1071939182068629526) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 6346382602065745772560) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 7379517379178834346028) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429788191944442740780) (lf 108862053679174) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 83418980840616371454885892) (lf 819744752848519196) (lf 8560262117887677497380) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 1080973871395962896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 8264961099116549947444) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 972852292208689160) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551816850382935736334) (lf 900814488306475052) (lf 9002902921859335503928) (lf 10551816850382935736334)) (node (lf 35737953542185) (lf 1080969474154692636) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 9298113881832055013440) (lf 778323) (lf 778323)) (node (lf 794689) (lf 76971183046668) (lf 794689) (lf 794689)))) (node (node (node (lf 4899282953) (lf 3522871) (lf 972858889278455828) (lf 4899282953)) (node (lf 57727112241161) (lf 918844280247222339) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806208975238779568176) (lf 9297933724652820332584) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 828744803063103510) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3449251) (lf 129752439291926) (lf 96217938927759)) (node (lf 61026184060967) (lf 9297870661063897497616) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 7896125292435443646508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 8707493781512778776584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838921751) (lf 131952335355932) (lf 8707691956389057855526) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 6420178592157042720796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 9298077846437966217268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135805995245751) (lf 130851011411976) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15100780689) (lf 864786796906020910) (lf 14496235600) (lf 15100780689)) (node (lf 105565532897460) (lf 1080987066340999196) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 9298167929425630068808) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 972854491232206860) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 8560027918612425900046) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 918833290969448500) (lf 1099005860212703312) (lf 88253503491431971867082756)) (node (lf 1466523) (lf 8264925058224903012382) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 738675560167014408) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3539273) (lf 1098959680724140052) (lf 13624270987)) (node (lf 128104447385737) (lf 1135019267223158860) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 7896107275837910876200) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 91269867372582) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 810737552788455440) (lf 8707610890496253411364) (lf 44533509398541)) (node (lf 26941189365777) (lf 7084333429808762830864) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 1080963977804431406) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958123) (lf 6124994647185017716744) (lf 1958123) (lf 1958123))) (node (node (lf 5972877321) (lf 963857187447791646) (lf 1098979471933243440) (lf 5972877321)) (node (lf 135802102669491) (lf 7379472334386467536924) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 9298059833138968330294) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852466233) (lf 6789068428839538032652) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 738671712145571973) (lf 3309861) (lf 108861181181966) (lf 738671712145571973)) (node (lf 30239724216359) (lf 963870386754863158) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559197) (lf 7822284265248361283614) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 972854493581082636) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3408215) (lf 91269531746326) (lf 112711552835723)) (node (lf 1417261) (lf 1135024764781297750) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 7084333445201925619756) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 891813891691561016) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 1134986279256350736) (lf 8707691955289546227748) (lf 14161191059)) (node (lf 16308936883) (lf 7527091316375616405520) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1080976072432517166) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 8707601867903835865096) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 1008898686447255592) (lf 1062968266563715120) (lf 1286173)) (node (lf 9076653868811560468630) (lf 1080962877084827676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 7896107289032050409536) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104597278908) (lf 6789140486433576091660) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 8707538824106122330132) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 954868679756505152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575599) (lf 9298113863140357341214) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 747682760227078164) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3178857) (lf 7305739397988488773654) (lf 1171471)) (node (lf 130304812884133) (lf 7526974222785304559632) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 7379562415175108132908) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1107994370387132486) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626117) (lf 900805692213190684) (lf 828753594659766310) (lf 99516339626117)) (node (lf 101716973740181) (lf 1080976070419251216) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109332) (lf 7896071253637961613364) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664461493) (lf 101164197019656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572064459407374) (lf 954857689941966892) (lf 1098979471933440056) (lf 86441664369572064459407374)) (node (lf 3825639465) (lf 8265042150715703230492) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 1080987068756918336) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 101164465455116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111943) (lf 3506491) (lf 7305739396888977145876) (lf 110512261111943)) (node (lf 31338833158153) (lf 1008916274136809539) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 9297942731852075089960) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 972859991139221526) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3416479) (lf 972859988790345750) (lf 10671480971)) (node (lf 61026049777679) (lf 7084306408210998558736) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960038027404) (lf 8265096202707324796972) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368015970476) (lf 639585917098639368) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532435) (lf 1134992876326379548) (lf 127554489745446) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 7379409283991684235292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1080981570393391156) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805189939383) (lf 8781541966586139164680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 123155906789520) (lf 918829992434565166) (lf 16375513168) (lf 123155906789520)) (node (lf 516157) (lf 7084306415907579953182) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 9298113888429124780108) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 6051198666989325418510) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 1138821) (lf 3375377) (lf 6124994650483552600078) (lf 1138821)) (node (lf 303139) (lf 1008901984982138926) (lf 134154915053656) (lf 303139)) (node (lf 1007679) (lf 1080956280149180446) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 1135039061183922252) (lf 15101305045) (lf 15101305045))) (node (node (lf 756683911430455428) (lf 3473729) (lf 9002839851673342902292) (lf 756683911430455428)) (node (lf 57727649128457) (lf 1135017065582231619) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 1080962877890134056) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 90170355744804) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3383707) (lf 8707836062781040951318) (lf 11745353871)) (node (lf 131403384971431) (lf 9297915697060171284496) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681671) (lf 9298167914032467279916) (lf 16040681671) (lf 16040681671)) (node (lf 201218077835310) (lf 6051198663690790535176) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 118209782145159) (lf 783713201077731358) (lf 1044926379995037734) (lf 118209782145159)) (node (lf 65424767508519) (lf 1080950782456741916) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 7379562420672666271798) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 8560262102494514708488) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 828740400520232974) (lf 1409359877)) (node (lf 95119098552453) (lf 1008913530995081268) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575917) (lf 1080962877219045406) (lf 4362575917) (lf 4362575917)) (node (lf 6510321745) (lf 1044920334828765192) (lf 6510321745) (lf 6510321745))) (node (node (lf 24740957921293) (lf 3178833) (lf 738672805482364950) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 1008922871206674499) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 1080976072029863976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 972868789379727398) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090457605750792) (lf 918813493921603600) (lf 891802890870849572) (lf 10035389090457605750792)) (node (lf 26941055115281) (lf 1080959577744588816) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396644407632368042000) (lf 1080969475362652206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 675614716265152520) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155849) (lf 131951999082526) (lf 15570108464) (lf 5973155849)) (node (lf 135802102669479) (lf 1080958479038251036) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 9298077847537477845046) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 9002677717688710758412) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 134149948997646) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 131953610481718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12684992669) (lf 7527172388865490616350) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 747682759824424974) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3359067) (lf 9076545764274534137878) (lf 112711552868493)) (node (lf 59926672416781) (lf 1135030262339436640) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 9297942734051098345516) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 14496784472) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946329107) (lf 756694358065217564) (lf 129753378816036) (lf 1946329107)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 1080981569990737966) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1108019665060905138) (lf 7305658325498614562824) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10478164998020038606860) (lf 783720904101576748) (lf 127555697705016) (lf 10478164998020038606860)) (node (lf 3825655861) (lf 1080963976596471836) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647496) (lf 7896125303430559924288) (lf 119311374647496) (lf 119311374647496)) (node (lf 16510730430) (lf 9002749775282748817420) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564855) (lf 9298167906335885885470) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 972862741596012564) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961376916589078724614) (lf 3244399) (lf 8781478923887937257494) (lf 9961376916589078724614)) (node (lf 1062952877763674252) (lf 6715326490739862650896) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 9298023798844391161900) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 5534653800828964536328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848892909928580) (lf 954852741669879836) (lf 1098969576328527910) (lf 954848892909928580)) (node (lf 134702859493557) (lf 8265105194513416765456) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 7822320306140008218676) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 8707691939896383438856) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671595665) (lf 1008900880973979692) (lf 13288210502) (lf 10671595665)) (node (lf 466985) (lf 1080976071224557596) (lf 466985) (lf 466985)) (node (lf 1810587) (lf 9298077857433082495048) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 108861046964236) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 8781325797102559870990) (lf 1138823)) (node (lf 1368227) (lf 131953072824366) (lf 134155988795496) (lf 1368227)) (node (lf 1548467) (lf 7822194193255813709854) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 9298167936022699835476) (lf 14832804045) (lf 14832804045))) (node (node (lf 900812294115631236) (lf 3211591) (lf 127553281785876) (lf 900812294115631236)) (node (lf 92919941079177) (lf 963882476215304259) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664485213765386246) (lf 7896026211044618059816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 1044925280483049499) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 711647910458277904) (lf 8781713111068560949270) (lf 26939175854093)) (node (lf 855780147877691534) (lf 7084324422609508073488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15973564614) (lf 7527082325669036064814) (lf 15973564614) (lf 15973564614)) (node (lf 132507192090799) (lf 81372987424776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 864780749256523806) (lf 12348489776) (lf 963870385950048390)) (node (lf 65424633159703) (lf 7527028272577902870556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270019068102) (lf 8265006136212335362102) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986815065) (lf 639588116121894924) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 1044913185855242254) (lf 2483200005)) (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 7527091324072197799966) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 738675560435449868) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3375445) (lf 7969732112650693017622) (lf 42334217805837)) (node (lf 3154485291) (lf 131955624009812) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 9298113868637915480104) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 1269808) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956873) (lf 963849490866397200) (lf 1071946878650023972) (lf 9731956873)) (node (lf 11215841098488869093392) (lf 7527082309176361648144) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 7896107279136445759534) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990184) (lf 9002686722688942260232) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 237595) (lf 774711505823563816) (lf 1098987168514752560) (lf 237595)) (node (lf 105015642742935) (lf 7527055294175667142684) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1080981570527608886) (lf 6510288981) (lf 6510288981)) (node (lf 8389566573) (lf 6789077436038792790028) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617434119) (lf 3440941) (lf 1071934784022380558) (lf 2617434119)) (node (lf 100616656707719) (lf 900825489529700416) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592311) (lf 7822338308443889827870) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 85221681266702) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3375457) (lf 972859988790083606) (lf 112711552966797)) (node (lf 90673421184014633310388236) (lf 138554572243011) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118760746303624) (lf 7822230229749414133804) (lf 118760746303624) (lf 118760746303624)) (node (lf 59930564993069) (lf 15973179502) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5704491029) (lf 783712101566103580) (lf 7969885242734605287460) (lf 5704491029)) (node (lf 64325255864357) (lf 7822320286348798918672) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 1135039059170656302) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 828737101985349640) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345229) (lf 864785690951942188) (lf 7969885253729721565240) (lf 14832345229)) (node (lf 3825655849) (lf 7822284264148849655836) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 7896161332227578953792) (lf 761939) (lf 761939)) (node (lf 1024097) (lf 828739301008605196) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4899020805) (lf 3424567) (lf 828743699055116308) (lf 4899020805)) (node (lf 57727649128487) (lf 1135012670153392192) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 7527046293573482151976) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1098963531162615828) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3375481) (lf 10066984982) (lf 87420906365063)) (node (lf 26941189349415) (lf 7822131135164449013776) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 1080973873275011116) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 630578719991365640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 828753596270444582) (lf 1237015)) (node (lf 134702859460773) (lf 9298167898639304491024) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 7822338320538517733428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 118756383326216) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100797073) (lf 1135001675037114412) (lf 130855172161606) (lf 15100797073)) (node (lf 106115288703145) (lf 8265105201110486532124) (lf 106115288703145) (lf 106115288703145)) (node (lf 120960373571738) (lf 8265105225299742343240) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211529) (lf 129751768203276) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 90169483231246) (lf 1204363)) (node (lf 29140078370853) (lf 819754099167117364) (lf 134156391448686) (lf 29140078370853)) (node (lf 1564843) (lf 7379481342685233922078) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1135039061855010902) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3408201) (lf 8560181044298291658772) (lf 11476770955)) (node (lf 128104447402121) (lf 131955086876748) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430052551) (lf 8265006128515753967656) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 1071946881670430756) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 774698305241579536) (lf 7305658340891777351716) (lf 44533509398543)) (node (lf 1071961176664227982) (lf 7895981161854204739600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855441318030) (lf 7379517380278345973806) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974511) (lf 8559955857719852957704) (lf 1974511) (lf 1974511))) (node (node (lf 3825393685) (lf 918821190502998046) (lf 1044936275599491120) (lf 3825393685)) (node (lf 93696104703966975552176150) (lf 6420241642551826022428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 7896107283534492270646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958521) (lf 6051198665889813790732) (lf 958521) (lf 958521)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 7305739393590442262542) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 918834384642531382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8389107741) (lf 9297978755151535980574) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 10403020812) (lf 843811) (lf 843811))) (node (node (lf 112709673787531) (lf 3490133) (lf 9076536757075279380502) (lf 112709673787531)) (node (lf 11745452171) (lf 1008923977362178134) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 9298167911833444024360) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 127553751547952) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 131952335257616) (lf 7305739405685070168100) (lf 1543675923)) (node (lf 3691421747) (lf 9297969740255699828752) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 7822338317239982850094) (lf 14430134419) (lf 14430134419)) (node (lf 16175169768) (lf 6789140484234552836104) (lf 16175169768) (lf 16175169768))) (node (node (lf 1302683) (lf 918826693899681832) (lf 130849266335792) (lf 1302683)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1135039059707527222) (lf 6510288969) (lf 6510288969)) (node (lf 139104664527037) (lf 9002686724887965515788) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3506479) (lf 6789077440436839301140) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 918839882200670272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309023) (lf 9298077834343338311710) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1098963530759962638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980976582794) (lf 3514795) (lf 1098960780235505686) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 6420169578360718196752) (lf 130303739125925) (lf 130303739125925)) (node (lf 127557845983368) (lf 7527091331768779194412) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091627) (lf 1044943975603830854) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626131) (lf 819740898585133084) (lf 8707836070477622345764) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 9298059812248247402512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716114) (lf 1080963978207084596) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664576181) (lf 1044909887320358920) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 918828892922937388) (lf 972878680488017976) (lf 10551960965571011592206)) (node (lf 4362543157) (lf 9298023790048298139676) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 8265105220901695832128) (lf 778315) (lf 778315)) (node (lf 3162371) (lf 972854491231944716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 1062930883168043028) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 954873077803057219) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575609) (lf 7084333443002902364200) (lf 12953575609) (lf 12953575609)) (node (lf 7449944167) (lf 10403102742) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 3187075) (lf 135249997512726) (lf 10671497359)) (node (lf 34637904994319) (lf 6346436645261274316816) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285601153036) (lf 8265060173910305767468) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 9002641686692668473352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650327059) (lf 131951864864796) (lf 108862791794726) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 6641539521041959993372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 8265096207105371308084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 15101075613) (lf 864786790463569966) (lf 15570108496) (lf 15101075613)) (node (lf 101717040857256) (lf 9298167905236374257692) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 1135039060915486792) (lf 8389402717) (lf 8389402717)) (node (lf 3178765) (lf 1062926485121794060) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 9002749776382260445198) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 954862087988478004) (lf 1099008059235991632) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 1080959578684112926) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624500363) (lf 3391821) (lf 8707836061681529323540) (lf 13624500363)) (node (lf 128105521160329) (lf 1135019264605519939) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 8265042157312772997160) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047028777) (lf 828753601303609382) (lf 7047028777) (lf 7047028777))) (node (node (lf 44533509398537) (lf 819744752043212816) (lf 9002758795676143108132) (lf 44533509398537)) (node (lf 35737416622121) (lf 7379481334988652527632) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 7379562416274619760686) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 675614714117668872) (lf 16040943791) (lf 16040943791))) (node (node (lf 5973155863) (lf 1008895937332641822) (lf 1107986671322202160) (lf 5973155863)) (node (lf 105015777091751) (lf 7527046286976412385308) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 7822338321638029361206) (lf 5973401685) (lf 5973401685)) (node (lf 860249) (lf 81373255860236) (lf 860249) (lf 860249)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9530114062) (lf 1105927)) (node (lf 56628540203047) (lf 963870381587324982) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980123837) (lf 7896071241543333707806) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 1044920335097200652) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3424599) (lf 7305658333195195957270) (lf 95117487743109)) (node (lf 26941055131685) (lf 1135024762163740739) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101460473106039095304) (lf 7379481350381815316524) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449976939) (lf 1044936279022436408) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 108862657576996) (lf 12013723795)) (node (lf 12282388627) (lf 1080963975791165456) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230546) (lf 9298077843139431333934) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443662515) (lf 9002749773083725561864) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 1008913530189774888) (lf 1099008059235991600) (lf 33537050976269)) (node (lf 1515577) (lf 7084369465202851627036) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 8265042170506912530496) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104060407996) (lf 90169349013516) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 6125057704176870785044) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 963875884313002048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 8265105202209998159902) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 85222083657748) (lf 7047258149) (lf 7047258149))) (node (node (lf 25839664226315) (lf 3211625) (lf 828744800177422358) (lf 25839664226315)) (node (lf 130303739076749) (lf 7822122127965194256400) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 7527136367765052981292) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 127553751547984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670533) (lf 900805692213452828) (lf 11140464678) (lf 117108525670533)) (node (lf 134702591025331) (lf 9298077826646756917264) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364884) (lf 8265006135112823734324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 7305739390291907379208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546511) (lf 954857684640227372) (lf 1107986671322398776) (lf 10671546511)) (node (lf 466997) (lf 1080973872201269276) (lf 466997) (lf 466997)) (node (lf 679963) (lf 9298167925027583557696) (lf 679963) (lf 679963)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 828743700665794580) (lf 92918464454789)) (node (lf 57728185999397) (lf 1008916280780783688) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7084360464600666636328) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1044920335768289302) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 3441021) (lf 1044917583902015510) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 7379454313390888255504) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 129756131049612) (lf 1080980470344876076) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298226494919463764140) (lf 6789041405042750504968) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 756694358199435294) (lf 129753513033766) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 7526983236581629083676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 9298122882434240004148) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 972852292208951304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 123158188507292) (lf 954858789453594670) (lf 16509747280) (lf 123158188507292)) (node (lf 499763) (lf 7379454321087469649950) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 1080981572004003916) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 666610813397794830) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p40173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a29dac67d269d4d6634c9358a7670b6421048e38fea238c35052b78e524ada9d8c60927494ebe38b8732a663019499853ad8a9a17ba9d5c48300ca163425353a988de07ea9d3c29701151ff647b87fc91cf23b447353a589b617ba9d1c83f065d4ba610492e8a74300cc045539f8e82157a9cec12f01114e6e07c808c90ef241c43b840aa73311041be534f841209b49a75397a55618b410153958cce1b0439586faa7270e149a85391806602229c7c20f24d14e3699a80e88ac300cc043455d8aba178c2b0534981264d229c5c43b05c14e262b1818ca6934e149a4538789224e160749383900222429c0c68b0d654dfe989846308360c3a9bec6b30cae0ae43878314a6f700c40988086a5d30914198883fa5d220fa9bcc03126ef04c4044537587de07ea9b9c58526e30ea40c6536f86da0fea9b6c3a907f10d761b2835d08414dae303862ca6d3072c06953318d1a120c99853678c56154c2e55331898a4cc29b2c6ed0e654cee23e838f26764d449a2d34511254ab6241868b098a4ab29b1c67f09214d860e5803701a54d7e39f8420a6bb083c12e535b8d821bea9acc3a704b94d5e343888ca6ab4d0437b5353904220b29a8c2090d0e091a959c68f25654d3e1798244a69b224c9a28244a697072c01b92cca69311f4341856509254d1e3bf869125814d1646688448aff15fc2f7534385ea09129a0c64d0ec5123e23e848ea67f172c24b85c4a67b00dc0e592fea6570e3c995533b8d0615b424947f3919a1fca99cc05701150eee34b805b094d0ee61dc841507754cde33486b6869b081c1a6532b84124caa99ac843100323b440053338ca6191c998c583094d4cbe004800503114cb6002818aa65719f4027824686ff0a7c265808c86f70dfc207837aa653125c2c7526980ce49a2993c7170f8949ce23592728323119c3e4418d832200440c65325841a00e4118476b89b614423b3c13b02c91c063b5863f0ecd1bf6380863d0df94c8e20687caa64318242824901920221464748850a63f1d343a78dd4813b1454287809d02114c761578302a6370ec498cc3a905454c5e04a80d0a62b1cec3b243a387460e74210531388c60eca988c13b03154c3e0558be491c721fc471421f840e00b4164821ea61b05841bc530b8d821bfa984c09502114c1e04a80d4a60b495c210874306894c0e107825f8d32097a93cc45d24f121be47a886ea6030b8c17582b301a54bfe04a80d2a5fb14c43a352fb84220acc010488d808e223297cc0130cad4bde343849188fa124297ac33908414bce209841f05c14bc610786950cad4bbe46c87eca5db05042bf853aa5d70a4c34a805904b52d9602a92d0966f2d9459b874b16612d963a6874f16c923e603b8839907223e43f7485d91da2172974c8f710b14b9e96e88a6911b11f42488077111a23dc3f648b391ea22ca972c1090a214b8e32b87410bdd4b8634486b2a5bf0f4c1f28d8691e7102c440890710ed1f963f288f2891b11f424652dd91ee223296dc5e70bda13f296cc207043d4b5e02b8088a5ab0d7c21047f98ff220ea969c73d0bdd0d361a6865f005e0882968c2b101360422967c75f0f794b3609d816681b711b43e540d781ae001c06d52cb8a3a0492964c77b0f914b1e0d8845702e20762962c75b0eaa195a961c4610f921a4421f860b0f7e1b040b452c188c21f2a95fc621036205cc0eb92bd8ae64aee45f882ea57318543df416d89c21c743e584170d9505a63de87bf0e7619b432b408f82d200240b6408d811e001404647dd80ae02323edc0030fba1f6a40cc8f510314ade23587cca56b19ac14886b4a567083c1d2829504b94ac623387c6a55f15542e252ad8b02129a955c2030c1a07ea954c34108414a9e19c83b4a54b04ec0c752a38a5e17ba950c60f0bdd395672a85eea53f077c0c4801702114a7647c8838a5371cec3bf40a18376028294cc0a901562e9a94bc6930d360c4294ac60924ff136c27e482ba4fe20aa949c25f0d2a1a643e652918d320972947c72925094a36107825ea51710e423d5289827e0622943c13b03114a1626d8512a5071ca4940c107062949fe48388ce82b3057c0ac8020a4fb10843a1877ea4f719343b2527985620c5293bc60f0ab149d61df847aa4e71ca43e55271841e1a6c12f47f991da1fe2472c8ed11c949be39d876290d3182427e47e98fd221a2936c60b24d711143df52698d360972933c8cf1177241c45d526590422342426c8fd109922fe3f288be9187230c46b8872a4c710ec92a526190c623d4411525f8d821be292ec2b10621496e34586b08d7719a43b286470d611ae635c863b0d7549663f38902a4af08441098420a4ab0ac417344df89be17ba929c411062149462279232a49f220c410c8fd10414936112844105c1492e1ab888310c323f44305249890a121c2f75247866e0d5a922c59f0a56150a921c52b0ae549061ad923aa47f0ce491d523d885610a45f0523b856211042105239835e18140e247eb8fd622ec2b9523788a2113c68b5235860610241ca5233866e0e5246cc8f7107d22263f488888fb31f6446c863890ab23a442a4853920e214a918c13b004148be297855a91f723f447d522d910248ae483882a9067235c419522988820b8a3f3c7e7104d489e41088fd101148960d8861f08a60762911c6cb083e17ba910c4e10a1d) (q (ReplayFast.packedGroup 6 0x914421880101d2024c04481311f791f8e17b805700d64504044808b021604c447e901d0fc60a4c80a913b226e19ec0268491112221f429286230b72172489c47e384c20dc43f190112026188c2e48a788fc744443f18e931ffa0e0495250138b7240423f1d3e908fa404c8888fbb04124bdc7498093005622541c087e3026a063a80ec10b02de129c9d588f727de19d480e85990b9207e40f78735189637c46e081ab0c42114c40a922b03b140761519121266a406c80e878f2041448688c911b0f1e448299ac26124a2012c1799067048a074c421818d10020e840748317012634bc2d58fc2a4a3404c888912f1f76012c9c948fd80ae022c13080890262042c17b914124a24fac9a6933506e212b49f4911b11fa3f129dcc4e30a25494602b93ef27561f12808d3b92032404492892f6a773149445388d925ba4ee48a892f722354ee69fb911727d24ee29fbc04b05e619f412253f590fa14929f7c693094d4fae149913b095a44da9a6d01d095a406299ad127095a44aa928d2e70a49419e02582f3048a4cd40754e93a5ee4d149a84e8f88e64ba2198c331107e090247ec2f301261a1c9c64371a0323f040499117224e0bcc025906501d204ec400818f10860e0412042f780ae022c02b88fd05ee0a5c044813106e24fd408588f50a2a1a249f888ed04c2450483285c927d2188c0f78511031a062c24284e1070200742e392510d56149432b88a70abe236496e873b26a21244341912086e3042c47a93f111da3a3c09d9311036e07840f38511259a1d9c24284e30042495c1b885569d1f23d413090651ffa069453cd3e9203644a49da911892bb01349da456ba69a4bda17bc3bf00ae4fac151820f27de015c47e808902164fac9bc8515077e0a8c476913f27ee1e84105c47d02de44ac80e8e8f1d26456c7e29067009a1a0c049802b0922224444a880101d2039c17882f703a6062c09a87e3041629e42b581d9105a1f7c21181bf03a225729fbc72904bd4fae1df805711ee0a8a47ec05711fa02249f593f5a6224fce0f785c8a7d7015c9f588f527e214543448297228223f404493790b9207e43b592510e561c6c8a39125202e44547df84ef05e611cc69053f18bd21442832d1272032445c8328fc104120bcc025802b012603a43ff88011086090412283810c6a063c09a87daa7df04ec288848509c600829f5d14127d64fb62569144a7d7015c1df82a311ee44fa47ec3bf00ae450447e88f5253d4f6639586b091fb0a8c47b88fca0bf449c14291509ffb4fa48308ffd20be4ed697b868705e64d329c9c09305fa4e360749335048923f647e914f095a45529a7d2f70d0e0bcc135934d912a211c122533ba67644ac135911aa67709cc1429110a5871a5412d529fa28612ac89f5293a71a0922928c6b10b8e172433486070abd241e1c0818c91fb12dc255915091ef1a6c25348f58d1a129a476c5e50a2123a601b93d891b719fc9a648d780ba4a7a466c20f2525232e02093b4919301149a748c780a64cea45bc053272522ae96192c0838b06bc0e241d5836207520edc1b103b51ece3d387b28447081c111421d840e0872110c2070441071e0d781c6839306bc0e441c1835e07020e1c1af0385222e1e0925083bb06c40ee41d9836207620ebc1b103ad0926104824884830824120449388fa124a122c2090489090e1048242892b11f424a4875911621d241ac88b106920a64458828903b222c40e480f9116203a43fc8d7116d206e46b881a8fc721fc3f1480590fe20123fac87f0fe91f8646687e0912723344494803919a200a3fdc8cd0ff5228e47488a2913723a444d480d91d2203244cc8f51131218e47a8862909323d4424487991fa21e23efc8fd0fbd227e47e889e90f7241c43d4139920e04e2435c90710d521f647688aa8faf23dc3eb463991b618e22f0c8cb0bc121ee46385e090f323242f0440b90fa102a408c87b08151f7e43c840a8273204409c40038fbe000a3ebc7d700051f863f080028fc71f8c0015363809a4d8a999c06526654d4602993508777120c1dd52eb841e4baa10fc663043d4bb624392eca5ef014c97b434d84fe0d3295ac68f2569050e0dc81428577084415d425b841e096a12cc20f04b107460da81d08473083411c4237841a08da119c20d046508d6106823484af083c12b44a78906129a1a2c213068914ee243853a8463083411841e5836e0792948c06325214eae34b93aaa567018c95952c988ce4b22938c06724e14fa6026805320214f9e20d841707694f961fb843907f14f8e297858ea7c3074c0755269852649a2175c58d0d2e0ea494d42e585ca104417553df8bca144a9eec09301d14f6e38d8734a7b3072c0b293d7802e03429eac4c7090616041dd53d38d821bda9e8c1d3040548fe231923e904f209c20588d710f90c2e097851484bb0a4c02c820f25d61a54183830b04b94f3e02c829326b1211e43f884684bb09741cdc39b08414f3626d8500a7971b0491053c98d221b0432b5291841e0ec494853c78bd2165a9e2c3a707f14f0e10783a70d3209629e0c4db0a1d4d661079358916323f4458524fa49e11d29dfc5070bdd091e1048246a77b1114210534d84124d8c17e934ca777043403b425f80c6083c1d8825ea77319ec24846318c621a82934c20f24d14ede07f8020a68708249a15269874a) (ReplayFast.packedGroup 6 0x42b40b890aea15b19d410584a922824bdc892889110fa045c2dc85249ffb082c254867522824bdc44a884711222004343804d0912449408b82f301d6092448381712549241e48380ea8ceb44548a0820b0cea44fc02584c70992016c9bd83b11ffa3f0c8aa9129012619f413793929ffb0ec402590ad228a19f41378ffd272542b63cf912aa0cf074c832c62303fd241e0e989070491418e34486670e561aca7e4c1110f123f22810d143098e44fa80fc6692701406e304862ca033183c80ac4db09f53eae23384209d27188c0fe4c9d80ae021a646c60b0f71236e476862c8f3b0db42ab479190f6207a33ac20b0952098446d84cb09921a9c14f867522261e8c88c4675991a405480d90190f3a1e4480f90210e7619d43bf4c8d809632348a793b522513236646895d0f4644da646c7a32245236e46d914496a3181c2ac48fd82e2090246dd0170416236c88a820b04c212a489293f7108a224c97b913e91b7131c3cf9142916f4b7497b48058c1213ea318c60f24fd082e80b863100b2082c14b868f04b61ae435b866706631c6c399420b8c62016447b8331041645048558049100a0234045810b006644fc45b8b51228922de8318199228520168a0820b066218c4855804900b223dc14988b7224a045c40288db11fa2d4489d48fd8b9207e40f783e51b7a05cc61c48db91b644ec89c867b092222442dc93f491b7067c8a148c782b6050a45bd1510f4244da318d017222a236c026914104160cc431888b7011a042c34392f7112a211c47e813124a205c446348fda5ee2244400804d011a042c85382f301d2024c0988faa91b718c4650913e916f098414f88b7266a445402693b520ca448a45bc29f194242b488b91272676045c179804904c20a7c89b83850482210c40080e9012604c47e04631a02e0cc41058631116e023409892a5011a042c47e9121222a01249f592f724a222540b88847118f09241799124916f18c4198820b22824a940248261116e045c8959127222219ec46d8e9325ee231c897838125ba44cc46e8691253644c432e86a0916f4a940248261100a04c445b91151d2605c49284b518cf612442e488910c464fd245bd151222e449c7e0867d27d919d61c08e928c630cc4105805b27de129c33a88b70c6123f647e837116a118c685890a50c6209bc8534b51993a05cc5ff48fd993a05d464648b78e6a37c40ba81731b360dc4625480596a205d40b98b3b06e22baa3f1c2f3048918c685890a5216a012c17e82451086236447388dd0c621c12198d0170fc6082c8a0833100b222dc14b868f011a022c12d810b00620bb485580490b921adc31186671f7e451c04984ef100922de198805911ee23f2198c7e304164d3c45b808d021604c48558049227e0cc42e481f907f20e047df912501264454747c68705e64a4a198d115269e22dc046810b226a0cc48924003800603a2198c26b0661201640280e8916f450488a88b7022e449245bd3f3053e44d49a7826127e60a7c198d14104163a3c024838506621a1c45b884511261254892817320cd0cc689382f308e60cc2747d0ad21524294853804d0d0e045c1798e8ea7e74d3c47ec8fd22814fb60499392a7d719f43439150a7d30ce41bb534f8416016c1dd93ef094e19d4855804927d2022c0468031021644547df809322920bf49a7914ca7d34504105805b094e19d4855804904c24de48928fbf022e024c88a939385e64e329bfc11720cd1f8e3f19140a69f0e3c949534d8d161ada402c523100a22b299dd137215a445c1c29127022e0bcc59d937f163d4cd602690a9214a4d3c85352a5a14a012c85690b1214e09bc9da5065870a3a4a82fc20f0d2a4d74010833f0285407699d913b222609bc89140039002000a808c5e909f91f8e94f805b11ea1f8c8a14ca180b623d253cc77f06e311940f242f79d1a17ba105c05705ee0024018820b06e2062c0e98a79011a042c6509011202d404e1238890a0230134928911525221a3c12d82ed01d6200444884910d064532650c057041623d489f4a7984160a5c17b826100ae00240c7838106e223d401980312282404c80c8fc1022241921b8c057041623d417b80310012450494f818b03a60dc49f9808c86e3405c02b8261052e0ec41b89125222a1a1c833420b8416405a123c87d0a41082e123808d0216015c17b8009031e0e040c581d3202245040188a7900661454476901d25220e9434a825b05da1c6c650905f009a082c075867b10022244248505fa0be44da80ed01d22424454928c04d25ee224440080e701d6024c1798fbaa243454488b826f224d40761b890139d264452808c2f7001200c41238057094e23dc9f78675031602340e9810b202e404488a912504de4512808d25120ce445253cc057202e3efc47e81110126129c47b8675222a012c0c5818f03a60e04073912510020bcc4218248848f405c53c914100ae0bdc01880090316074c0c78033227e0ec447682468763045c0888fba848f098402b8381048e3a4c02691150762082c33d8491112220040738ffd81263efa53cc05705ee00240c5818f08ca4eac9f787cc848f405c7df81110126091c47ed3ed227d091e25388f70cea445402582471086200407347e3896e451217bc0570116015c3f188f505ee45041308297053e444c80a9123226e1a1c179804b022e))) (q (ReplayFast.packedGroup 6 0x38dc1638e231cc604641468ea129bf0bd43408045065e20fc122428d851a068475d4e9588321f2a720ce9529be390274ac2c3058e3a52a76d4ed05f20bcc75554ed8bda179c2f58e4705ea39524edc9db1d5d53ae75082f31c95387e0dc81bb1c3d276e7668413083e0b9c2f685e70a0238dc16394e113b553a604286af09a1387e11a820d0c8200824edc1b90376275c4ed80209c3b387413182791c3d3876742826d1c39539ea73827b04de3a12a73ce9104c63aa2a72c0850549538e33d888ca9c338dc2778ec4a9bf0b1471754dd82e6075a967c611088a4b3a119c36b0465536e05781c68db31b643728656a9b319b42ab54d790de2212363c6c70bdd5356108820f061d534e2fc942ea9a305f40c18020a99f16542cb852f0b95533629785bf0ab1532e1b994aca9930adc18a54c78dc61b5c32b54c58eae1d7432b54c3864e01c409454c18c8e18ec3b454bf8dd2140aa5ec5f9296d52ee30c94b98dd24052169c5e90b250b3e1698401059d4f1e9e38516a96f10cc05381c6a96b0b141ac54b3a7061442a58c44b0f7951d630c9474a94f109c18d94a6a95f01842cb54ad8ce208e218bc5db0a810c4e18b8417062552ae03084a6a9530c64a53c2af05a1529622294a38d9a1efaa50c6e909f5527e38c9494a93b0f641e68d52a9371db43e4549984964f9c188549788ce1dfaa4ac46b0f95524e30587bea9231a6412c548f8a6e050aa46c4a30ed5522e21f87bea913017c12b5487a75623dc1da5485885a085c1ee8358a907138c05054818cde08d29fec66d27fa1beaa3fc7410a7551f642b8302a8f719bc11952598fbe21b41c848579066215a0e4d47724b20722a3cc581094d21fe338866f0f81177e1ab885f10ce21dc43f85df0a8551de36886010f6551d622587bea8e7100c1ab54718e3603e4289546f8a56167c2b9535b8cda4d6aa36c4e301da0282a35c7730ef251a637386db0cad519e112833b06e9512e305844908ce1efc3e487cb0dbe512aa27c449289d517e05f945ea8cb0ac407c872908d60c52a31c22506e9518634786b0a8bf02d4010545d844a0a82a2dc69d0f4951661ab87e91171515e12783b2a8ab1124a29c60b0f79077622b862102f21dbc0ee839528a321bc417544f8c1650d2a26c69504b1512e3488168a893099c8b25447905222e2a22c2e1288719bc11b5441844a0ddaa1fc52f0b2150f62508656a87708f41c9540f8c7e503aa1cc0e3201150de42a8870a86b1bac3df514d85324532a19c6ed018e0b9aa18d2d30ed150be0a681c4a85b105c171542b8bae13d2a14c6d117f1509e459853ea84b152c2f7542382ea0e52a10c34b10ed507e19b8876a82f505c279541d82a60722a0dc0f5062950663478258a82f228c41254158ce208caa09c821102d504617082b50ded503e32686f6a81b304c0578b86a817092c18752cb8cd608ca85fc0ab01c60c740ed92cb1e4b20344184f1da17e3c9402980511e393c9685f8f47009e3c9285fc043008a011c85f54098cd6501e01a82349943132465052138cd2484a918c05d24615016343824491f3456c08c88f8a8074f74210540180be154a9ffc029023223e49f650178cfa405a247c05f091d4ff63268768a7f700e411a470980761c229fcc063074a4d729fac03b0ce20dcc11b53f3917a15ba9f6c65f22b54fae42e832ea7c319ec25a802911c7197c47153dd8d920aea9ddc64d0c7a1da29dac65f0cee3efc8ad53ad804a01049dd5385804a19dc08d88e391c601da9c1c57b0bdd4da61b48164a6c70b0c197534f8a1217ba9a1c6812685148603b852110fa1fc2384c29b0cd61c1e1b482368c671c1c3198708a69319fc012811b11194cee26e86caa5df4bbc12253358d1a4bae26286b6920f018c48352a58d36096a949c6230409494635b86890e6545660259158a2b700b416192d8a2b3024c0879392a2a322cc2f0514f8ce208da8a6c0350115452602c808aa26f19ac11a511580960bcc33e92e8a157072c0fe5021888e0b8a80bc65f0d413f2601880889f7f4a7446f86a0920f1a3c335935d04b608dc91f82348acf105c1734231806a08c2282c035010d13fe27f85e50a09154e18686952519123e18692c28763154c9d6420b83a607fa075d01701d601648a08907052e4dec1d880eb120e0a5c02c937b0d1e096c176820b099612a47e48fbf009a159c88a9383091d3efe7e4804d01d6241c14b805926f61a3c12d82ed0416132c25492911f7e3f0c8ac80930d064e1a7dfc04d1f7e4d248a64fc9920e082c264913e8acf450c2b390aa9f8b20a40e3490781d6016410584a922824084244804d226e0a4c9e7937b120e456c7e286830222024c2488891100203a417692eb0a29241e89b80eb00b20a4c9bd93cf22823f24810804d041612a433d84911122200489b80eb00b20a4c9bd8907224a452497582ed222945267df80932266452289bd1372289451e16c82498d8a092289cc45b08f544de3d09134a26701349b182f9270944be19c8374a2431a6412d5021841640843cf9144a22f0d0497e5115a1563efc02493dca16b0ae432b50ad8bd2144a7fec4db09c64da2483c3a504ae063417693e0912b17b428848478c8a1bda33ac6c90493025c15d40eba02e445433a804d2282082c254868725ee224444a8801108e3ff42659125022e0bcc0758249120e) (q (ReplayFast.packedGroup 6 0x107c20c81bb036e042428683109ce312a435846bd825e14422a9c48929e9148676282331d5e154c35e8ecb0cce17b420f84130a42139c71194f72a02143c288872b272a0b849da8c811d8639b67508e6584da4d5a290c5211c453206148848e937303e409945218d7a14842578ec28a4338dc75785530d7a3b2c11985ed083e104c2f38521042a09e417084fd1d864e549a48ece8a433a7c75785530d7a3b2c11985ed083e104c2f385eb0a420b8417b89b904c2387474492b326b239c42cb8e9b0ada4b6c67a49b9a6923a5a290ce9f004a3abca7b85530d7a3b2c2f685e709fa3a9c4dc826105223a8c0228520937306ec0dc820d036a39b46378b8f1372008401d822d1cca05346404e6d84da0a0c7368ea29d4f3abca7b90131d4d3af67678ec11c953a9e75794f70aa63b2c753828326c60a4475e53638bda179c27e86bd160204cc2f692f70a1e3b062478ea09d4f3aec7538ebda5ee3a82753c7092566398c0ca8e769d3f08cc2a986bd1d3e3b2a74bc8e51d2d3a7e15e85ed0bce13f49ca850e9cdb3af495987091cf206547324e359d2e3b043848e6c8d7b154c76586bd0466107c20986671d2a1b04395906305220b8471a4e5d9d8e12e476246bd9c4608cca8186671d5e1af4130826d0506387474f8709266a39740d18ea68d7b38dca81868d090654142548eaf29ee08cc2f685e709fa541c7678ea1008a0bd49a1884310ba1af4382d3631d151af602293431086239c42e868105ea12a433384130bce4ba4382832f0d7a0af437f87bd266e0a6c2398ebaaa0f08cc333841f0372104c0dd86c10e561bec35a82e1044e083401055059d5e53dca8182330cce120c2f6841f0372104c2f381bb09fa5414360872b0df60b841068021044e418aa82cea1004a011403b87ed11b24d0c76755038aa63b2a899c1b9036a00ec9b44ebf85063afa718ce311d563a8c8998e46aa03009471b54ff86362c6293dd27b0df13a2613c82831d1153ee14a86b29c5f00a40128e2ea9c7003432b538781264e1a9dac4a91d964e1634486b08aa7154c728ce2309763b12726c0af1611154e71b8eaf1c46538c3cf8ec71c46154c0dd81b9041a120c010803b1cc61b560ca93851ced154e7578e2329ee1e7c36a85531d1653ec7284553850e1a742f685e70bd60bdc9ff93b5008a01040218ed91d46393473c848f0aa60e9415553e19d864f8474554e3804a53dc1438ee1a9c63b0a728c28727fe4ed40208ee10a1a3942a7ec64d0dfd53ee14393ff276a010402193851d02143472246d5804a1b529f0c04727c153e618d8b10a9eb17b428751338126043c89953ed84f64fb2a77c6c125e14f3e0978108a70b06e40db858303154df611682e0a6eb046c7594e8d84c20a241408ead0e0e3a1a720c1b9036a059a71ad2db0df533a68318e9493b7191437f48e58cce17b42f3872b0d8213f437d4893908a224c24a42339d5e08cc76646d5850e538a281ccf3029e2e7a146c093021e02ca119c413083e0b9c4ed828d0466388c71b85ed0bce140ca7c80331cc60b1ca708ec511ca04746378b1304f6020436a8eca91cb06d45cf8033006a104c20e81b700fe0534666937506e91b5601a803311ca1a2436a933691cb06d45cf84130bce10742f5837d0abe33340a98cf28dab06d45cf8033006a104c20e829f06ea4e12369c6690d6108ce1198e368d7f12ec2868ed6846717b42f3850104660b1c209841f05ce538439b8cf8846708cc13c866322b620ec42e88e529c2046416386d50fa20cca119c28d13b608cc35f803b05363aec0d08e628d7f0464163806b0826107c17385ed0bce53bc28091410d7e33e4357850d19d212bc746423384660b1c209841f05ce17b42f385030da609b475046d3a9c231ba119c119058e01ac1468413083e0b9c11982830da6123c0998af68da70a44745423384660a4414a8e8884670a343448119058e276c005800d0826107c1738419091e096c369866b046619349be46d3891e01ac35fc413083e0b9c2f685e70a0204cc8a084ef162508ce006866b25e23aec20e85eb26b208ca146c9db00160034209841f05ce17b420c85e70bd6488c14683110d7e09843698279050e0a0c9e7841d0bd638bc71f8e350cd61a3c9ac8e40a79f179c2f6841f08320a343698503062a104c173811929c20b1c07c8b129c83195c119c2330e8d1b4e711841f08320a3418a812f13b600d472085e70bda140c209841f05ce106414683110d7e06d42f594f91c6e09ec13b8ecb1d764f3c959837f1da639dc76385930ad22e8c67a80a9162d1afe4ed802329ea53e4162866325b220ec4728ecf29f2198c16286bf0da5216e94e885aa9f3388c01a8e8aa9eb0a3417689db004653d47208e8b0cc64b6441d885d29ee0cbaa7ac41f08320a3418894f513b553de08f81191c7553d601d81b71cc606540d094f19cee3aec1d2932ea9df13bc8a0428d93b60a347678e4129de38bca78826104f6098c71f865b1c6153c633186bf004653c496c54f382164ea2a77c28d1d9e1afc72094ef1d16198c10f94f190762394369d4e10da553be745826104f6098c765865b1d410a361468ecea70b0534666465b8d1e096a146c9db006a104c20f82e7051a38dc1638e2329de3a8412d869b0d1e3b0c7658047096a196c14393851d8953be17a826d18d50a3601d803504c2) (ReplayFast.packedGroup 6 0x1974241937500d633a410a82a515fe01dc020879a9c57047c757479b8f3601da57fcce90fe6238480b8ea08f3706e40dd803f008a0084723812d12211afe32e848305ee01ac76680230052009c9ba8e8b1cc619bca7582df04720da4154465d85ee33a47668eaf0cba008c0138ec5023e4f84731866f05be08e4a6583691da21e6c75d465d9d8a047c6748ee085ef3a541198aff00be197447286bf05ee3adc76b8e3f1d52009473242f78cba2bfc35f8233007e239467482f7108a1fcca80807685ef33a432e8aff0d7e239417b867b2a02223217bcce90cba2bfc35f8ecd0d8208cc02e805f007e004c00a88e50bda179c2f58eb11c723a8c73c93ff26560bdc76e866f0d2238ac32b46bf8d7e3b7c25a8ed49c573b5c71c8ea31cf23b5401284bb00ee1fb446c932b1dba1e4c39d8eda9c53104c2f38b0182d210643e448c98d0e232257fc8950cbb2394119806b19d2019c030865d054a04cc753871716091976035823300ce2bfc154806511ca3abc32e806b1ca239fc8998e6a8cbb01840328067007e33a432e8e3f1cfe394c7548b012719197603085ed0a26004c76686c10cde0054349865700c20194033803f19d238ac7238e451c5219f401280770fda1fcc46c88e126561a8472c865d0e76395a715c067007e00146748e2b0fda23649fb8ea09c5701dc9d68e2a95ff08cc472806b19d239cc75b8eb309762bfa739c23300c2019c472806b19d239cc5808e8715ff018424d813315fd3a1e25d8ea505e6393a739c4190466018420f8067061e2394035813315f133a6766826119d239cc7608e8729d608cc0338e5f84c233a47398e8729d608cc760805f1cbd3a1e7468eb705023a1a746c28704f23a4272fce730bda397c28b4e73a79e388a72fcce904c23b0434a8e9d27f2397c14382791cfe3a4433794eb0466001411b83691cd706547354e5f99d209847398eb705023a1c33794eb0466001474681951cbd3a7674e8289050e3ab274ecebf1d6d33a61308ce89c6338c474e54eb807253aa70ece1d1d3a3a1c1338e20a9ef1a3ca7d54eb8cde0b7c11a54e780f64ed29f5c12b04654f3e9e793d9800a00c411953cf9d7a098404393b5826208ca75ec5ed1d794e8e2f682331d7b015475e539b8066059a9c9c10b01194e3601293ad012603943f65387883e104c0da81bb01a6035c01c82e2a6eb06e40dd820f00ce00829b4c2e3048b17b40da85e709f6035a0bbc2fd0d024e32072c2090ffa2364122824101ca18d40bb87d691c7099c25d867d11c51afe25786bea54b019c9525363910611d29abc851110d404e0da8fbf836e07ea760cec11d3a0a1c7544ec184da09d475b4ebd80b61442753c5ed0a253a5e9f68e3b90b60cba71bc0f3026538ce17a93a3268538be34493d89c4b0b1c1974e1b836a06dc0fe49fd8cce1ad2472c9fd11ca3894a7b8e1a9c5706e40da80271c5e4da47154e2593fa239408e81191c49387e343849493fb2394119805513fa38a408e8e4e93fb043c08b8e3a91cb08cc71988e51c92044475948e580aa4dd471047059d863b2c2588ec68a43012c9c942339d8a1484472820f1d5e107c0dc8413036a10740dd8e37023a08cc130829705260a3c170870509060084019807f06ea3a5c7318ad5029a2c2a382cecb1c3e3b0c745867b27da197c7df423393fa08cc3828e1f895a3b0a382c23313fa2394382869504b60bb47578e37023a1c0c11d8ec31d7a19ec026938684673abc11988e50a42083c382869520c6096c20f81b9082606ec2418021006a0b8438d8e971d8231ca4fec2330e0a418c76547059c6e3abc29088e513fa387c76285ed0a1e0474147820f0bda06e40dd81b70906008403f851302120bb43824e1f93fa17b42f3852111ca083c27e8eaf083e06e420981b50376387c7538e3b1dbe53d424192a500420bb401a82e1228209ec9f68b8b18de20ec05493ea9d4f1484472820f0bda06e40dd9013006a3a9a809ceaf11ca27f4a7a92a505da38dc08e87059d963a2c760870510b64fb2760cecb04f63a2a753c0211d3f120c2874e1f857a3a5c01a8e1e93fb17b429088e5083e106414b868f04b60c544fe850e9d2f404c71b49fd89924e6a472c521083e10640dd81b713fa239418893ce91cb27f44728413083e3a7c1708ec51d5e06ec0db8ea71d12042471c8e970e36047458c4ea793fa04bc2904e978bda179c2f58e3905860bda4feceaf29d627f2580ce5305e63aa24fece370832107c18784131d3e0b840da8b01138e253405792db13f92c067628eaf1c6e047420c841f061e23942098e9f05c2148411985ed0372179c0dd84fd1d2e008458094e720262c2403f8c6a960317b456dd3950a2523962f684890a223a9c2448413083e3a7c1708ec50a423abc2f685e71c6e53d447284fd15b612b47654adba9ce04740da8ec1160204bc5a68adb015e2c42580c08301022b4e5698b01015e2bda760c1b90376008408e81bb036e04bc084871b126d23961198413083e3a7c17088e49d4f3a9c3278413083e3a7c17082330c8217b42f384fd0df6148420c8ec126931c6c188501385863a2a760c1bb036e4f3a753c5ed0912144274fc5210bda06e40dd820d006a008424185111d8a14847578e37037606e410680350042120c2f681b7023a04bc084850f0e3624ea74dc4cb0d6d3a5e2418ec29d13)))) (q (q (ReplayFast.packedGroup 6 0x161c2534ad98e32036a529c45707a605c40ea8831105e2154437923492bb06141b84913a57a076247cc417081a0b8a471c1db1e4a049a470c5130bca18b246fc62102e6076246ed25308f5166e2cd9242916f118ca05481388da1f223c1c71701b515fe20d840f044a0b8a296c605038d05562308155275e37020aac461116e36fc2358d1f08da30e45a080e308ce361c226857f1b7205542f8860d0c162f2c6e180a9086e071c40f922b03bb05c40ea415582aa1e0c230857f1b7222dc6df8b4108ce361c2368c3914a6293c2358dc1264e18b42c085850ee21ddc2de809d0a2a488432b94c71b760014373866d1b8605c466e93070e9602ac7db415588c222dc6df846b1a3e11b461c8b4101c6119c6c3844d1b7a18840bc81db105e206443788bf1b824c9c316876d0b3215cc2bb852d0a5607ec96f81bd03ba06a40d58397066e009c0aa92f725ba204a3e1c05f26051e0e23087171b8115fe23088b71b7e11ac68f846d1872119c6c38a53149e113420c84db0c1217bc93f87050e061c7438b87c30e4618b433b88dd1b7a14d42bf865702e2199c33690d121ae1e0c86c48dd98722d04071862103b620c442a8303055e337406781fa8e0b1c1428948cb8dea4ae245bc46d08c2223631182028f3702a40e34705a612018428746d58f9e370a35fc46b0e321f1a350c37502ae4bea33dc225055519de6998dc106462d5232ec46d03c90e0e204844f08ea0e0c17f45eb80720b7c11c4399825a4cf21cbc39908060e5a2b5c60f09b64a8a2a9c5bb0b7216ac6f7430d837206ec32e42f78cda4d52020c69728f100960128e2300820bdc02a93ea85ef01049da805b1129091e7618ec709563b12020d3d919d206e40dd85eb04663abc020820f0042120c123888d052e0bdc48940418bd608cc18684a919d206dc02093091d1215aa020c30d09523b349ec85eb046606ec75782f7008206e42a98483126e00822f5c30d0952016c02c80550aa733a433b8eae861b4f6475e8088848f3b3435f8041048e33a43828eaf061a3b2a123c5eb048e016c2638552848f091c2f5c0251c45091e12385ed0cf6154e9bc8232848f091c67485ed095217ac2a993d90d423adc76b879b0daa3aa4288888d8bda4fac46f850e8dab1e6c0dd81b700a6257472993eb0daa04223cdc05900aa3aa44ae8e528d431a84a73879a8d7f06d40dd86be8f373b340da81bb27461afe16f80d08d434e8c2548ce90bda04c4757830d0cf7015428846779d863a844ae8e4a861b06ec0dc8677004217b40db8ec31d1619ec32f86a11276237417b88b726123a84186850e8cef06dc1078895261215ae1768ec31d42014c2b545eb8aa617ac11980550e2e3a9a2f5cecd006204c4020455389a2091e01282470996388a123c2471d9a199c9c294f4869b0a7417042f79d8a045c72542479d9a1caca7a4041836a06ec068803f8dda034a012cecd05ee009425486671c5e53d417b8ecd0bda00fc1198061069a144a01fc4830cee4dd401f80610f3500fe0128ecd05ee1064753834d1cba4ab43e44025804a154c7614025804a19dc2419375007e1e6c241867726ea091c02280411c8d091e20c84830cee4dd420f830f1d5e06ec0dc803f0042009417b8ecd19d2091c3958e4b1d420bcc506403f804a0bdc76684830cee4dd47578ce9007e0184123834d8d1a199c395849b0d61091e1a68ecf1d8a06d40dd85eb057a03642738ea12686091c42145eb9c663a82012cecd05ee17b411992db004a01842f592f315b500966748eaf0aa608cc47292db007e004c00a8ecd05ee199c71c802500ee1fb446c889500be3a8c9a18ed90d821cac344888d0ded17ae11982f700ca01842f58ebb033639da2f5cecd0536418c75345538aa654042a980291d163b3417b86771d5e33a40da81bb05be1afc0688ea112ba04b472545538bd6154a35fc29129d517ae2f584891d5e3b3417b86670d821cac46586f70df2031c3b588df0d7e39b246fc1bb036e0c3402f8108869b047c1a648cb8cee17ac76688df091217b446548df836a06ec06986f501a118de00a92f88bd73b3417b8233002a004c2f586890c6e22363608e288c6f3b3417b85eb0cce1b0439592db0ded17ae0238ce911ca01dc3f688d90fde08cc23e8eaf05ee17b42f385eb11be2384031888d0c5e18dc33f8e431caa3a0447c80930fb604dc0cd8e3491c3122471894ed2809237e472823300be3994446867f1d55232e09685108fe7143418746d585da15aa33bc677000a08cc76682f729ea1a2436a456b8d0e15aa3cdc12d1d111b56005800d0cce104c2f386c10e562c0437b80cd0df11afe08f8ec48cf305440a78ad88cef001411980371cc6068c36a8ec685ef01ac17b8e511d951976106803900410bde76582f71d890d360898e4e85ef197417b8ce90d7e1e6c01b8039119619e428681b71d16398c32f8ecf0cee1a8446f929d069a0654a7846799c5600e401b848319d23b347458e631c96197c02080770fde1fcc94e88e104421a841a886790cee3b447698ecf0d821cec33692f091971e6c002865d1196042c08f81151d123922465c2f70f3600e435f8e8b1d420114471479b8d7e19742418ce9037206ec9ba8e2b0f362bfc03b87ed11b23abc7458ea1041a232c01080611c952bfe0dc81bb007e0114010820d1d091e6e17b86bf1c56) (q (ReplayFast.packedGroup 6 0x54be48287b2a5e70b5c2104f8fa71a32d2350cf5b0f5e3d6201fc03f05c1093e018808682bb54f4220810b2a8a299c531955d25e608947c78339049e0dd4102815d0d413e3eaa2810b040654f4aa2955d25e60894a978f8ea5e7042cabf958104064bcc19c8a670216096c34c955b076d56066928c970642096412b94890d1e018cac680e303ca3102aaed53d2a8a56046c7810b04060ce41d98a6702165572ac0d5450216560411282a1040654bea97953d14c6299c08582052b061a8611284410d415606a9e95451a4a325c11e83212b015516220847a8d435514926841b0d413e3e155868f25e64a3277ecefd1f1e046c8155577888255daac6cefd2b1a409a979c05f25e5044677e8ee902223d4aac7c321196955fe02c957eab1b0a24817558b80ae0622ac4cf41204604347e55587a5a24c241735585892e143aac1c0572a5956061e7915caaff11042b0937b010e08b41ba957d88360b82a97c225088200cc018952eaaf7095c0319489021607941015579847a36caabbc22f0cd20ddaabac6051c5e053cab155738d32017c12d5571891e1972ab7c0552ad2021aab6c6b325c255ae34587c6aad3001c08455678e064b02ab2c52d244e0482ab1d44724895586435881eaabf136427a555d8302556e0bd8205036e1104aad92fb0841556e220822d02ba0dd2aacc23d079e3d0aaabc7030f9555160649544aaab015c0c7555380620b82aa8c107061d553e02e92d0aa9b5134a4887c6aa97117c23d55499162205aaa3c2550621551622081cb017244541ba50ab86ea42ac9265543801e034aaa0c10724f154fe0a2837ca8af0604a2b553d88de3a74a8f50d188d64342a9dc10b040554e69978c9caa6f0ac4940c46925010bfe41880e310aa0bfaa9ac171072954ce3818302aa631c5c39a552fa49a106c1ba4ea78c263a9aa96c05503c954ae233877b2a31548ea269522a78f018c9e35529819e185c9e65527a7e21642a92c07100e6327a74ec10b1d39548e93894890a2954860858204aa3f1f4470c48cd88da2332a8ecd4d18ce3a3c6da54c3a98636d2a8dc41b06f9546638b87ccaa2f2144418551586d60b8a940c71b2501544e22294daaa23028c0e0550fa49e0702a86c40108e9542e06e81d4aa1301ac1555507844a0b92a82c6cd0f754346392871f21a1540e05180ab03a2185c70254f59a9a341c15794f50f06319aa80c2250dda0b92a53d357294d53fe3759474a9f7125c26754f5a456038c85fd0bf0bb2076a9dac4210cba1b249da54f1a49205a297bd2b71ffa1a6418848cd919a4bdc75454ed9a8208f46d454e788da51344668ea8a9bb1db499354db8dd24ae2a65c4290f35530e65b823d1a9952fe38b8704a96331e40718c04a927125c28a547984264452a3bc41506e9510615a8420a17f06c49158853217e21da983d3071a9542d606790b4a85f2e140718bb0a817119c3e5540999863a145d853c9a7923362981c1032605501691681d895ff4a1426d810315fd4ffe22c81daa76f04149db523b83720cec91d40fb820203ea9fbd02729124572748c0e308b23a429f5d4a727c3214441253d981ba19729e4ce8517894cae1f1932aa76b03f415d53ada3321ebc8ce53a388ce4e3638b87caa70b1d8c1bc537590a6207a9aac15702ba008299ec76306f54cae1e68c90a627183c27d530d88864c32983c0e318c94c0e07e8020919b097c466805f0cb94be61918d4aa5ef500446692f380c60792978c17503514af620d8411083e3eda929c41b08220dda07dc0fb004136b66d681731865490e19e8746a4830ddc1bc803b046948d64f289e90cad2b065608ac50cad484e300860517c944ce27086caa22b0cec01050d1888248ec92b833d0cad42fe17f838b03a942d630b81d09d471de4751501786560ca46384ffd86223b7418a42458bce17b412285009f6f495c85a84209dc3114c2278c329dbf0c8c1948cc29dab114476a4edd80be4d7276dc71708ce51ac3e64ed987f23b5e11282a49dab113c68d4ed3867a1082767c17903a93b1e5f5879b1bf13b0e31f863b0efd3a7e2428e9e9d5b11047564ec1845e0b9275fd22d08e93af600b818e9d770cac1918c789d6f015432e4eb380b2095a758c2b10882009492082e09d5f026c15d4ead85c63aae1ad84209d5311b43e64ea782c20742752c7250cad3a8e3b986569d4305bc2d581aa9d3b1e0c1014e818da23a02748c62103b53a3e07181dc9d1b1c7c99d4e8b88ca1082744c1790c420762743c5e909f53a1630294b69d0302ac1684e798606214c4404e778e1a1c4c32b4e73842a0aaa38ac0ab29851c3e38787150cad39b622c90be9c6b014c74748dd8c2638d22e8c45d11b905de0258176862f174418b490784de4452148c291120d166e30e859a9cd70c8ca7f4e658c425372731c615297d3976217942e9cb31104a2047e3806e3ff20d9c04b0fc504e60d981389c7f10cc71f452d886e14b272bc0532809395633392129ca7015c9884e51886a51da727c26f27ed17ae33785ea9c97120c9ba4e49887e524a723c6192961391614e940891ef019c47b4e4388c24b049e487c89c7f180ca6d4e398c06493ca6d4e35a9d619bc11b8e3182be0742717c5fd029e10dc0e24e2b84964c4a714c427065211d26f7c5ff296d1e6e301879a960311a408381e495ff143c2f78adb8d2e) (ReplayFast.packedGroup 6 0x5412629c61525721b749d94affab42042c06b8c331dd22bfcad28b931956053c7cd4c33814e4c3a57fcee91d6656947e58f9b047a53b40a78bc4910f2ec46618c791a8201c40a78def2826567217fce9d077e0574a9282ff03d23b7c61983eb08ca2bfc6838d4d1bbe32dc228842700e211d44438885101a2064629812101ba571c70a8ea103c930cea9282ff03d22bfc74e815d1dbe341c6ef8427077e3b5423a8db518662202629c15d1a0e110c05195031d4e051464f8e0e9867341c21394f52a3d2bfe3e8952505fe07a406d87171bb9212e57f8ea8900f1abc39a42ffaa4a3a740ae810b04060fbc1f484772b425534aad955d055e201c633845905fd201e157815d1d3a042c10183ef2b4211dc1f48443077e10d46298c331922038c0389557100e205442581211d02028c6d18ea70c2e36a40e885b52be9314e1578e9d0216080c23b83ef07d255340ae95a10886115462994b1180a3a3c41888552ace0c0a629c2af0216080c23b823d204601c47a085612b06093c043874903a24cbc4808617217205c4629555d8216080c1f483ef2ab9549674e810b03fa081423c83ef07d257eca9287831b65549640980db08da55340ae8e9d05d65494ac4c78319695496038958285d71a44ad081b708da495c085836d06be1cec94d84210cea1b2415d8007001e006c04d80870cae1974ac487610cd20bac2c2823d09a62e4c6559525029e3c2aafdc7831a9557e6661955d99b2557463854238ede508aafbc5370bdd57d60a281ac9ceb39d43ef55f3905e57b640c81a8abd71d240a29244a87b144c28a84e1287957165488a9500414feeaf893fb06e93a76ae28443036a3a7430c94752bda11b406d92570d824eca74ed5eb1d3a3862af5c7d12bd557c61ba867106f157aeaf58ddd1d3b57ac74e55ef8e2e136c3825357a6ae0b42aefc4e10dfd515e23294569d170ce47454edf9dbe577c69255edaa7657aeae284432b5155c631085a12ae157a66d995e7a592384aaf2c8330815547639d95b70ec551f6381947c85ff319ca8e94c305fd09261248420abc71b1437d55e188f6117c0fe55df86460c7467155dd86ee105423d55c38866029c18e82af2b864f869f082d0aa97552caa855db8cde497aaecc46f0409575e1e58474abab01740c455d3863a1154a7a55d187ce01c40d655cf8d1e4a32ae2d5c52a4157369848005262d572e2ff814f0b6a1522ae4c3e70355240621a8e5112023a02ae3c18503c95716aa8928b88be4a2aaabc45910a6555c18155c3886637bc76355c1aa824b02adfc76f0a56167c0bc8572ab7b4f8416555bb84fe4592a97c8292a5d55960539564ab7311849c655b78cda19a439655b59a0e029c5fb55af9e863ccc13f8f4a904f06bc41342cf904a214416755ab904a029c157885105955686ad0831d064231c2ad0cc79064e330aacecd41193f16d40d6415d82ba567430c81b5193e110408595a10dbe080c2369257276556860ae94752b3955ae344956aab3b327ca9055458ede550e29589138c42244aaa0c71d2b4154b6a0981aca85b17fca165515a612001497f5449849e00c4aa1512baa2a44aca248f56aa2b56dc13a82812221538e2ff8429285b053c0e2436188360d8417153b39026036c34894f0a5e70f941f38c96a15704347a74ebb9d76325c1908d249ffb11041b982df03a1327e2208c9f07de042c23d822507de110420a841708be42aa652d42d08f5327e0ae95ab194a327a7c7c4411d5a0b8c2f3836b0f81329622e810b1c364ecc08581fd08ba0fa4aa08f8f0d2a3ff264fd2f302ba4b3c6558441119632942fd95ab0b6a0fa464889bd077e042c23b8e1b27662e4c0a780a90386208c40c81ad035201cc0b78175193e32c465a86eb2a2a522ca7185e30d261a442cb55158dd6567435194e2a5e756d4ad795ab07d20574220810b259e567c70d9257276607f4466881301b61a44a7186df06b653c43da92f3001a390c19e837d2b4a5452979c10b03fa0fa446692f32a2b352c03895451b65538eacf84410f765454a968757056a538a9d9c4410c32391ca3a836d06be4ecc0e8552d8882232ca3a87bb06d64c02979cc9d2a5a021a1adc44106b64bcaadbcf3504d23d02adad5ab02ba110408586eb29b6567ca3a87bb2a2a1d5c1b58211056a4c0400686570e2656ce3758732ab63053c92255af88ee56aaa8ac4412a2a1eeaad6c45d08f5554e220822d2aa556ae22095a988c211eaad3c00d003e059aad2c561006600440b355a38f961f2438e8ea2ab431c8ca62559f88821d7437887baab3b1bac397559b8152070aaccc3211a95565e21b879aab2b0a0c143826d22e5564e1358f44aa7b54f4417415d82ba1184236953aab2310dc91c558d89321452abdc68f055544cea3491330cad0576939815caae314ac4895551821607f27fed3f91dba079234cc6991ff94f0e19c83b29f1f0ac4aa8415d82ba3e3cac6953b02ba3e3c9e183eb11994f0eac693c32af60e94ab88ea8ab1b0fbc1f493c3289a1f1aabfc0730b7606aaa9ec81903553e3ea9e8f8f271a3772811c071064208f4aa280552afe408aac1c10b064208f4aa291670f261e548b2837f22c5560633487369d6f015c75b4f8f9f1e0572abfd38d260d3e3e1f483ef1f1e55fc9c68db2aaff556caaec321047a457aaadd38d1a955516190823d1e81))) (q (ReplayFast.packedGroup 6 0x7c1a2561b802e00240695619802e034a20ec41d25f948e621792391c313b1e21796111d8d585e94e92d8ac2b05445f556138892232ab07c20d041e0a8a97cd2f91bb9582622f83f708f557fe0a995feac0b089c06682e4abdb0bfcae9c43b29ad56d601880d2a473053491c42ffa4e60bfaad5c6e90f7156860b981a8aacb20840e0554b8d5e1cdaa84c2a32b420aa20a4c6111c1904e60a48138a9cf10fc3de54d788b650ba17fc2ff2aa152d63a78356a8af185437493cc86631854a5c42ffaa421e0c68287831a960cc421f81b708be495c6298bf5055e0c740ae843f05fe360408580d728ad528e21f847aa8af053421981c11f36209404788510c22528c168542f87da11ea1a4c34905954f667448beea48f115c435922b0722075411d80dd061d0cc619895509d6757b4411433186625482480c44f1c51026e184809a86633acc19895b517ee24046da8e1902ba360c217814d0382207c9238ad91a99491e68382ed2ba524061f68e19248e24046a6524782ba360c6838bf72b6a042c18e942e9d0316ac0d443319d660cc492349018496540a198c15d06622eec3a6896f12e65424a6b954b17620c74157890117ca2fd496088130e161c443b98ea30db235a6355873686635424742882310c6029ca6b845f02ba042caa593d908f6103c6b48d110e9a0f7c0a694b5066135a6a2b8e85104a2144053843502ba0c7415794e71d021abcad58d711ad201ccab280dd03ca2574a43876aab570c74053815d021650be0a683df06614f66742882310c6206440f8853086a352c18e82af285e1d3496480db1c261c0c1ef814d0b560d5c0d4840302de4f6418155a1806a52b2aa5c45f2a95539e18e82af29ce0b42a84d4d7174a34140ae8cd10e9a10bc4f289e91d3a0f7c0a688231032218c1ac821525924b04409870b1a023a8c2d586ab2a1206b2aa5c47b081e104471581df116d491e0ae924729631e0c6c05247a4e652c45e283df248d52c693983c52961539e3668736857f0afc20554b5886a52d4a9754d7a9ae1e0ca1754d7a4e60efc1f694b1a48e4fde3c18bf4a48f4fdc21a80a71d0a2094411885110c61e0c6a5831d055e05341688db30f5e491aa17c15d1b0149ee336927aa7ef05745d28cd919a210bc74e814d066e583a9e4c3370e9a05341ab53ad88a611d2759d5892aa10d56170866f06a9327e01c888b8cd608da413c281232d0d5601a823684930d5470c8bf5049205749648d810c0a0f9c34cd51f1c26053472e85ab2a59174633582e486ab092422d938c84935484124954b0822103421d88270ba232d2198cfcf11d241ba124d54b0822103408593c904923acc10042cfa812222a124d54b02ba10ec9fb954b087605741248bbb178a2e941e18327042e448ca0a947b27590926aa5843b279210442068c9f0492336419382171b660b3c36683308493552c2068411279210ec64f842302ba042c1e183370d323a74411886306aa09247a7814d2c1241ba74ec6051cb90d5610b82cf0f5e0d5234cd54b081a10449e4843b1d3a174635f87190d32174264fc15d0216334419380a72c0a3f3c9928c9f224600140188c331e9e0a04133919722ba1a3c76e5409a9ae11d29e4d5212a96057421d93c927ef360c6da83c329614f26aa5843b2b4205749e48bbb17622f1411e83c327ee4574a73942ea793552c206843b2b42581421195512c26502468d8cd92b564f22a04d5a1281208f4a73915cac2756840ae8d551a2208f4aa6915cac2310bc2ff8153038952c66c194b11a0e56d410b8fcf264a448a744c4571d11583e41188630e9a0d5ab06c4691d650b3e05382cf1d0950260ae8d1119862ec4a0483370862085c0a6960b9046218c1a956098ac200cc0088164ac0f05e4310839528a20762413c15d190a31c463c8cb719222e4c19b82af086a3a1422a87a7104d56ae10b95aaac0b05741e783db1aa9552e085954b0409580e3348764ac03028c27f55ffa4c20d5a481c9030fce3972afec0090022021aa97c605086e54bc296514f85ce0b8c01c914eab1f563cacc8c78abf7006400580d2a1573f3c8559026a50711a494155f983021972afac6c30a25571e3618516ab8700140b355a5888a0034a62837900760ddaacec00f000a0352ac1c4450ebe18443e0555d8d461264268555b87a60f946c74de98b7616d46f4532ba656363c1e78c96aa4f1b447015525889e11d2a8fc0711969541624b9526aa07041ca7a4c5f82ea05c462f54f58e360c4aa76c64d0c8a1dfaa64c819105d52c66838327196d504e33686f8a7f70c9c64b415da4e6057215bc2b729054f7627092a2a61f466489182c91f9d408e2218ea702c24fea752c3752be208d2390c7211d493bf632286f89dbf06040bd80209d67041c5808c3300c60c3a750c4392b593a7665a83271a0930ce6198314993f4c5c068800f056e5324619c30f0d2a4d7257fd51f1bb9221e30792a285ff30cc5d280a919ed026e04d93dc849301c4638415d82160bfc222815d2a4a06d4101846d0223495c124410d82223bf408681151fa90bae2da8e08849318640da947527661b0406d415d85fe111474e815d021611dc70d82eb0c3251d4723836d06be09240e842eb85fe3a74967810b1c36111423b925702ba0fbc1f483bf03fa221c46680db102657e46298aff00e22e4c64895c305d6) (q (ReplayFast.packedGroup 6 0x10fc46f9353247149ee0278b6ca4271d3c9e451af903e217c819c42f029a39741ab85f10e921ef23d8c81f075b48ac96342fba45621ac43b81d505f60e42027c10b075a013c10142ef82e63c82027c461009e49cc17787c925821db4381958f075a352c9838c6514a636ca177c04f24e60eb496482ee874f06d43d842efaa3e352c65a8c651c260f9c74885ab049305cca9e404f874e013c1d68249036a49cc97c92c1087a118423d871d0e46495c3e483bf07de1db43d88d4b18ca36cc6c0903305de1154747833728a20e4a819cd4b18ca38646d98d8108aa06c43d384312bca3a3a1d3c4670492013c1d3902f887a50ba027c3ad2a76118402787c89b5b317c6d64b65ac3a57fa027c249087a06d4230925725821a4438e804f0f631864a78404f875a49cc98383ad049210f4a6b846108f60fbc93992c10e3a1a443d882bd04c206d4085927b2426158c3b8902f2aa240ccb2e87c30a1a4c1431b952122ce46bc86b865904521084027868722622d9424a8f5b111e00a4b0b502fa582092421e846108f606d4309852f2546142c8198793205e0a7c08681cb0abd484e3b683ad242549ee0da95690e0214bc30985ef0a1640a23d8c249087a11840da92570f62186472394750e7619b4acc47b188c2092421e847b07de535c3d8503188ae58ea3d8c461049210f423d83ad036a042c93987b1258240c43809551260e40ca818d273075a09240da93070d2249ec81987930f2a40bc81693732012549c818925f8cce497aa93c7af2a4e36d42b58c5ea4f74a6c93d856b2a4e40c2accd2491c8555e623087c8aad31cec3b2863b25355546aa8962b1b0555463a69652aa430fb41f783448c6f3b1c31b8656a8070154ab48088a76b04fc2105305acba5752909cd811b6631947098337078a581a3d8c4612cba4b043e4809b26091a8600b833f28051a666a5957919690eb6124811103d22bfa1d3d27325f1044623681b508960442184c3a907e904fe1d6813e85ff0f7c1f28d5e859f113c16742498216081408581fd06120924b17861108c210ec06d881308f60bfc130815d021649ccacc93b52c124b241d485c50cba14341d384d500e237a47aa43a7aaa20232184c10b03fa1184124843b08f60bfc130815d021606dc40980db2c120e741d483092592108432e959902060e9c16b850505fe01c47ac8e190f621a621d3c0db10261184124843b036e0bfc130815d2c1211ec18483a90cba1434285959925920e9c909912b2ada418ca9080710cd21a842e283b11e6a3c2c7ad83511b05484e4098461049210ec0db82ff04c20574b04847b073a510406d830907521974081959925921dcc92b810b0ac2021c9bd800d05ca5884379921317ee360c702814d01523e6a909d2130d31597600b801102114b8e92492e28c6f18dc00d81088d330bfc0ae83e704c22fd434c8d80aaa314342665415a82a51ec3dc5521899e1ae2124c2492a41314e0db925718a54ed6230843f2ada19a433387ba84930924aa8413f827e5972124c249087e057417f8261276a5822b2fcd770b4235ea9dac0db102606dc230847b06124ed2b2ec7430689596e19b960788ae581a124c10b2bb2377408581fd01b61ca41244309873a0ea421083090cb909260ae82ff04c2092423c810b03fa036c4098e1b08c258249dac39d07524ed2a0ec42f0bfe5072b2cc1af03622e1285ac4472169491e0b892469c63184c22380c91c61595e0319288a7eb07449fa82e0acab0cd43a493c8ac2b0534b0a56538e9635dab28d41528f61eeab27c337279159362128356ac970b041a95649830a2c02b23c5350bdd5916ace8fc8ac870bbc1c856418d2e4b8ab1fc51b025158f60a89244ac7720bc4379534ac7316ec0d65637855e10b43ef5535866e0f14a9a563588621ecaaf2c3372bc958ce2ec92c6ac6321841ab5627878a0d5ab11c84d0fbe0d2c16655279c32549c68255ff8e7e1c82af6c44908410b3e1e082ceab13017c98453c9885e57fcb084ec78032004c0844e8188da06dc92b95ed0f7d232e709814d1d010bfea909273021607f49e482ff02ba58bc2f88611119632ac5c98c852c22054c217882310c622cc7638c91066e0f1ca5a54b1878a0e52763d2c919621d3c92248cbac5e1844409843b1196057408594d7119a3b1c5fa86eb2c461eec159873b0ed208a4b184ec782ba52c421d846108f60efca6b88cd2c5e1844465815d021610bc763814d1046218cb1395891a36350419b94b4ac4f10bc21d846108f60efca6b962f0c22204c46586eb2c461eec15987490e76589c3b482152c631aac17295b50549562621d94d71b661154ac4562f887611840db9257291657b636f93b2ab130cdc217843b08c211ec1df81b724ae204c4658ac51c0605343cd881f104621ac431942306ae384c3a487710f761bc472153c9a79255429fbc86d104239729e4d589021607f4af693c927ed58b6307855eac571d3c70753c9a7925542a0fc455283d589e0a68358ac474b0438588130e2210ec23081b724ae1084b11961d0dce589a9e4c15d29624f24230938d1c3158a634e806b05494bc62d592f0ac4f204c3a18e42ac4b498472e53c98f0648e441188632791582e217814d2c163972b11d25708420b8cb0e87430452195a9e4c3df085e4f246d956218cae3a8c39187ccac3f0d0c210561d8ca6) (ReplayFast.packedGroup 6 0x39c4b7056e7890647a242dc85b06595b96b6684a9002a0034045529f89064a7c8a056e385863feab70d1f5095a48022b6c6830ad959aeb3584b3097a47aab6fc4b11ee15b6e1f784392b515b36b6696da9ce319043248e70adb73dbc24191f5095e47a2b66d6cd09065b6ab6ec1311fd55b6e7b584ab1ed9518e19c844128c55b66a0b9596adaf00540068088ad0f120c2429686a82f02a4a0b54e9890653a2b69c483090a5b4ab6ac82311661502b69c0f70a215b4609788daad9f24d40ae8a26ad0f1c5c287516ba2d65a1ab66c483097212cc8f3439f82623fd48a082c323610e6e1cf839a972318ec32286fa971b05440a68b908ff3320c0a78b8c851b5854642421f858600b4277821f0ff20a32332c665058638ec8ad56cb8f7e51d430581fead93182ca7356c7837a07fab62c5c30c595abe263808aa5df09b408c804525de5abab61c12b049d499e93386288e0f00ec38356c1a9d61ccab20c4832c815afe34682a8a73b01549ce56bd825e235ab5dc2c525b13f0e1628fc2ad731a2434a82a48adb01442b68494a023183c808855ead6f114c212833708ea0bec44056b5829e3acca1656b382e24b1c1e295f2a5430fec1db422389b64a82017c02f0cca088a9d0c05727415ac606284fead5f01141368076ad5b00cc8a451cba3961ebc8e456ab842e0f6c8914de599fe1b446fd451f8a3e2d5428c8b5c8a3f147c28e8de4abbb10e4aee56a9850609f489655c38022570a652c43b19495a9e20b847aad4b481c3d79202ad47070c9328628ad4310fc3dd569f8c1a0742917c6070b7a48bab4ed59126a60762b4dce5d26a6237ab4cc4db036e05b406d88130dde1b7439192e2ad2f10fca6d55bf8e46143a99dc6dd267555ce377875b0f81017e02f865aa52355cc94855af8c4256faacdc6032b3553de21495ae9d9f115c7674e8d85723a32a69c66929ed0ade21794d281ff03fc15b5695883e0094366841305cd5a4e014914081cb01240724e39886638e2a43c065290d5a4699f84d10b955a3e13d8263230d587e0dc961ead1b005c0b3568b8866071a142c285050609dc79d55af886656bab44c00f000a0362ac9cf5304ce45828b5d59322d609b47ae55938506564ab43cf5122be09c48c7568588a6237ab41c8f70a294ffe07193fead030434089810f022e3bba771c11f023a3b8ab3fc065094d4126007800501a13c0e82491b098d731ac824811f1e0544ce32b82b5226541266359048acfb59ac7b7567b80ea5722948d29106e252421bbc415081a0dda12dd44d2bf2096a84fd09f058e3e8ab3cc01700120352b3bc13d02cd59d613182791e9159b6106966cace718643e055af886e339a753c4431d4d231e29988c6ab2b0cf4ad74e8b836e3a2a8b2d59522c94ba617a92e8ace3028cb37c429038d59aeb359200acdb0844171566b896a47a26e2c5f50be63712b34c6cd0049599e16282c31fed4d0633693410dfd5996334866b06ed598e08e8ef0a5d31a0497456619dd63d3c08e8f6086c311041b0565388660c9471c563b888a53143e05595ab2a58ec13782851e8558eeaca8f4b04d63d9227dc61509f53a960b38ea4a9fb18fca7e5479888651e41bc8377041a4d52a70c20d29c158be0548b72ac57271c48c831b1229271e1948323138d58867448a5eac3b030401048c78676231aa03c66f280d276e31d89daac2f31f418d8c74abff1d841bb55e58bee17e42fa8be8ab5f1d6497e55998eb20df2a12c007000a04222a8c5512849563e4e6831913e9538610782a0a23753847664fab863e44aa755c415081a0df25bfc82b03b10a2605580a716fd0a061b18eaa84eb0ce47d54273a23609cc13a8269050256ba139d11b051209ccad742759e6e09d4889511ba236563c132827d2b5d563e8b982671ec9446e89d911b04e23ceaa8dc41b08220df28b2d51b22ba45941448f40aa37546c7ab82731e9d546e13a8271232d4e1625386470a7546be335866926020b9417180372a3544562c3934e963b19ac9a64af795ee2c7265ec5f70bea373263bc443036a31b692b9115084131ae08981171efd2c7658e91af270a31b258eccbd18ee0c9c58e4af798d62bdaab4c6470c761d8aa94c6ed2a51549e2f2850eaa3f2ca418f8b06a8f73f5c1649128a87720ac0ed538586320c7457e45178bd2145a83ac3790e762c26af8938495f3433c7aa819520e92bde57b8b09064a2be2635c32906460cac635456f8c3a15ba59cc3d316713af60078ebc95ef0c6c18f8af6a473194c324877ea35f0c8418c8b0ea0674d4c74442fb88b206c417d4c5388da314a0b6c61102da1ee43df92c5081a21c639187ca87bb0f746c0469988b2237a1eed27b07ba07cc5fa43dda4e6352c81992c124f607b46328459196a11843e4876d0e060f746d9869907860cdca1d886d10e221ac41088551196341421d91af2471232e18c947a87bb49cc6a5903324f607b46328459196a4b241ee8e1302e6237ca6488caa76b06dc9da81e4a6b7391c9ad9474a8f70abc1805325a8f64c9427f54518c224b143de5033a4f607cc81983df1b0140ce8198d80a85f06a440a881710d620841ca83ff285940ce93d81ed08c21f243b6927320654fde9fb9534a60f16ac97cc1732be6237a819cbf518ca352c22c92f91b660cdca9a886d1042218491c843f20654be696494d71c26))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6e21796b48d7b17c435e879a952b187c22c943b0c5129fe25a8f6c94cf50b40a7952c94b300949244a0b8d5e02224f4c1512d6526fe3149265056d20ae415862893471164b4d497382ea5ad24b2c3cf042e0cdcb054935829a06a23cdc5f90bea2592327c55503a108de23b8420846b51dc23d401fa3164a7c00f89352d9e462c5628235090a25cc11b842f14ce268c1eb92e5110620840e0879b0146398c54a401f8c9e5aec4b9800d003e006c00a8ac523162964ae284870ca627a406c80af137e184496781650abd26fe11a801f001a059c7cf465388921bac3dd464fad7625cc11b8a67134608d4214800d003e006c00a8ac523162964ae28603038a2084441882311661d2432984752da2193c5058611063e2aa44df94e914fe16cc2a44653846e0f94533464fad7625cc11b8a67134608d4214800d003e006c00a8ac523162964ae28603038a2084441864f0c92190432984752da2282c18d9235286b1124a1a56d1a93e2b124d1c9a315895b3610b832522455aee94f918a94b3185452c56a3881a4e329aed611288e150a972c23714ce11d411b8a6723162b1432786490c820034329801b126a0c8c7148a0b246a0ac4b0984490dd6034c173518b846e5b428b5d68502e657ca4d1c45108a6282c56c89a2a24f03147534acb8dd6522a55bc43f2b5129167ce8f9b1f2e0d3c16287b2944f05942ae42378c9e192432086532b722b0211ac483002a003411a869d148a25cc893814d22d6289c56589bf23162adc035808b046e133255bca4512e605345138acb137e2adc11a518b948a462a565d6a314ce29144b9814d2db6289a55bd6bb0d3e29fa522c6bd0c32184c5658aa902a24b94b6746bd836a492211ac23522d625cc522815115524a7c35e4a45846a5b3a35ec23522d625cc49a81450c82194c24386130abe05743b242378b7e2adc0f68973134605cc0a68a2707ce5a8c9ae85ab14ce06ac40a95a924560fa47448a44846b08d424184850d7908d611a89bf046e25cc0a68a272db6462e5338973029a5a8c51342ef8c2e03140e84237846e24d411a89bf05de462c55496cd0b92184c0da848525455b3632786490c82194ca748ac0a3170bbc241918b09a208d44df82ef2316193c32486410ca61abc560518b8a7a172a177c48305dd08de08581450c82194c24396cf02ba054455486130abe4a7c3b24235828a1924320800d0ca6121c00d8261046a24d48b5897323160d1c0a88aa90c26157c3b2844b03a208dc3598a5929fe035211bc641001a09841a3823700e23cec10b89e929fe013a8c5c2352d9d45ae0a696ce846b120c11a82ef848e133c53f4235890608d4177807509a229fa798c44b03a10bbe7b8823587ce09843248641003e005435b82351e62289c0a6815112e62aa42df8ab703e6079c1fd89a303160bba798c2350c82098432486b71e6225cc0f98a670fa24a7c5654f31ad46299c21c8145224e16fc32486531e6211848c590c78efe1f22798c439156e1924ad481ed07d25b84522929b1b5a1dbc79842358c92190413086b7032a08d48b5935d2d9a25cc89396a30b7e299c863913987d244e2b66c6410ca65b3494f8762ad9b1d7c56592e583e65b328b5c1950c82098432486b707ce007c00a800d0ca6289c11b8769029a16fc4b981f303ce0fec0c590a904f2432211ac145090e08d4513814d02a225cc55486130abd08d613081450c8200348b5833926ba462c1be8a67046a5a8c4b980c303a2186497256a3828a449cb5192e4a6bb111421c96d0a2d70654324864104c21adc8b583f9218e16fc89381f312e5431e3248261002a4d74522801f0ca62adc0c7877f0ede436413690c6a2d71924130801526ba45aab70c01f002a062c0c485bf1552449c0a88973144e4a7c1f496d0adaf10e48c556d195965b363e88a66ad77120c34e84d0ad47121c3af94a18c22157a972c7d11595447e19b83c70ede581a79fd131223e09b479f529f836a186492451ad8afe39628c5c33907d20de28adc33907d2116c1d95127829e2aa27e9c483002a121400d927325c939c60a796a294e705bc0ca81e501ba048a52cc48529412746b4389d109060054242801b0a2218b43059273021207c456887d114d927461238483090a144409784cf150520fe2428487107d24960da860d2491216e306862c907f06dc2f7462f84f6098c8c5432da35a449c1648fd2848f091c4e896e52d9a12a400a800d011218bc241832d2d9a468414b917704c204bc098903d22b23f9a317c483065a5b348d0829722ee0a7494f8261124a12a431796d70216120c0978131207a3f9c17982c310b6456a196c2472d9a12acb72829722f21a1c12384ab2d9a5b948d1829722f20a7494f84a9002a00340448261124a5b34085812f026240fc7f482f303660b0c41f832c8cc7198cb5d4925848e5b34b7289d109060a7c4928473234212ac8d149d1890627448f584b723cd274625884ab23ed249624191c309564702123d6cd2dca5b9cb70829f234a471423996e72dc25b94b66829f238a0a7494f91a50906091cb748797240e296449287b70892480c16289d094b319043298a730ec61f3c533860724912496b748e7123ea5b3424194db14b2146c28c89252da2299ab75c60b0c595ba6b7296cd2dce5b8414f91c50ca61e5c90395a9087e10e4b014e71adce) (q (ReplayFast.packedGroup 6 0x5352b4cd6991e4e437c0d09058ad335a64789819b20fd5a660cb81951ec159f618a92e5061d30ceb3a8c32acd759acb3e96df1ed55a1e1518485135d59d6007800501a558ee24b876aabe73accac8523382f20f1c3b78457246555162cf9544aa2f181c43485c30bd21562a63c7a70bfa21e27a5c0e3055e0754a8b82d085730ae499d4e439c863644a638127824e3d2cb758db69e97390c523c7d11b21049e7218d91148e1f446db844b03ea2cfc0888c351c8e1d2430695f31b56049c7a58da4abe7390c6c883e50fa236dc0888c351c8e51d422581f5167e18340da85bd0b864b3c2aa85511b5e06346cd83f503a213e40b98da50a36437a093c5fb148e5314093846b1a3955c6334926e9c87390c0fb8db29c8707cc59f81e9186a187c2dc95f32ae248ac4678e430c515876a2f87c8abe71184af99475087a291c28e8da50dba4b0439183a70f91390e2f98e431b5557ce6db81f70f9e36caae2c74f0a8557063bb87710cad5556aaa800925ad56ee30f93feab4f029c9f094bc9c8717d46d285f71b6e17c42fc8bc7089655cc5238e4728ea1d5472154a1a48a528446f55a3892e1642568c2b1061e495456882e0ab2716d41f296b4aae34ffca77d2731a3921c6af981d8824f291c4558d9107ca16d422980e3064621c49ff88df0baa36bc0938d9b101f1704b7541278a3601cc29f8127101e22e2438c32301c6114c418922b10aa220423a8e290802336c181870310e1534622287bc90e353bc43884611b2211342248a470f8a1db43ea8db30c161efc36f81690eee5342a77c4490f7a182c6d994ef258255063ea8d90a9df11243de860b1b6618446d585ad1c8e2f1c3dd86f10bc6291c8b494ef1aae1d3c9ae852b1b5e1dc43a384150f9153be9398d1d08b2291c22487bb0de245a43de86111b56178c921876d0ee25346a518dae90e3291c22494c51b6621c46d585ad29a236449608749148e1124a628db32c2636942fa941b0e3a1c8c6ab87c9074e2f1cb088153104622cc2a454e9892e1442438ca47089218443df86df10e2465aa68c449148e5314a63c7d51b65531630587c928be1f2a9aec5ff02a64d72a51c1732ae15286459882ea2d31c8c38e865685bb0b5c16e842087131a2c3a18656870b0e241c29168a8f343641c390b8a8ef002c0098086a8d74fc4994534384da4d0aa34cec32701517e34887bf0d8205a2913c6c10d26195a090c121244e071a5bfc61f16fe18a21b7c4e10e3a144a16dc03905b60dbca56523184ea1dfa006c00d246151460069698a8970034a3c5133801a44caa1ec00d2c7531b60068c6c98ef003463b543b801a51429aac00d26a905b6006816c9dbf003476f4721801a1c82a0dc00d2a814fde006943c9cef003473b53b7801a57029bbc00d2b454cb600693b6a607003498140fb801a03ea868c00d21a13ede0068fb6a57b003495e4ea3801a3a8a97dc00d28d53b6e0068edaa5cb0034a7752c5801a51a2387c00d0e1d390e0068e42a53f0034a685265801a531a36cc00d0db1497600694c482b300340ac5249801a517a91cc00d2895417e006905ea36b003497d5197801a4b12455c00d115505a600681688caf003432b4021801a008258ec29b163908d621c8234a2434a749f643b7a2420edc12b5173822e03a289ccd8519a61b446b9512d811200cc0e85113ac6e220a80ec03100b64dda7e9c10f18fd3d6601992d69e97003493984db036a391ca3a855125a61bbc93f87692a821c1274fc52f0b7a155a74bc14f0385212e38b884a839310dc05781c89ce3106c208837498ff09ec1618e96816f003405b961c971b0f7c1f28c7e8ff32e343fc4e63864a33e2568c00d0cde53ba186c00d061a08ca557c00926592a6e9018feb09de47d2541c8b3114129b6915968494b311a4a0d4a4988ba4972516c0c305c128460a281c4935305345224979886650b2492c925225a44f41418f3c924b24947b3827923312496b5482771eb1121680e848504ee09ec1319172890b121413295ba90f703e4189483f85920b0c8da46bd895a12ec7b5400d801a3a7a324d1412cea564a320c27904c609ec7a54487a226448c1368f36890b4574134919689071e0c0fd43178a56053c18b887a848f3afcb42400dad0e003200fc4392271006e2d78e70802b038c18e9008801b121400680150c2a13ec3668a58802b398c492400d9cc6007c00682470e52006c00f883f003e00545418485090614440968233090e04bc35e96d30c9219045368a1108c226a422c94a30f921714b48876d25921acc52483ef27ee28b241fc83f12f12a56096823292774a6c3e449258036007a006c00d124a007c41fd29f00371f3c568400d9cc62a544bc801f12761f3c5688247001a006c7e981b7107e121c30a80d3153602a455789792b4e053c7d04a959cc6007c12385990e5228444bc85f90906121428896d301ba2a544d44e63848e398c315883e9cc712142418511002a3f4c096862b046649224e8c0c72529121e242848707621544a5042479cc6042c1238483099a133c4e8801f0c92190453686b3052e0a7c2418485090e3f4c23088130a2211ec0ef840f0b220ecc91c4e639cc6091a8c5c3ef08f5398e32486410906133c26686b3010a24ea541c93b0a3a2a6a536c7d514d9091e1238a82958b068482d49bf8bf226fa554c4292d69) (ReplayFast.packedGroup 6 0x5384035960f04e2192c321800b002612a43588089025e07844e685bb264e0e7c1a78980873f0e7c0b8817313961dec4f0439f87ca004c0d58815245648944f287d113de1c5c28a92ad2dd50d3e0f787d513c90786a70800b002612a4044812f00d6083c1088213069e05bc1cf8427136607bc0f0830f142e0ed41f285bb035620644428a4106362912520c4750faa3b5250bc4a9148a0c6c50b85850b9126ce009820f003a084c4d94a1787ca16ec8ca439f869e53840098261041e0074109839f1367062c0c4877b08ce0ed21cfc5bb0016004c2548089025e083c108820d03a607bc0f08a63061e27d440993ab136606142e4839f0a321dac52a49b38b7604bc325820f0caa08343bf8a330b0a0f4c8ca839f22e240ec11f937e869f538400580130952022409781312c1e083c1068a1707720d3c51983d3136605c432e898e869f083c325864309521ac410683e51366290475c834f02e20c6ca7a89849d730f9410783b90c96190c358820d293e1f144f9872b06364c3a74cc6191e6139be107821106260c3c395840d2d95290610783b9042207bc520834f06362914234830e94831f545204a458faa281a50bd4e10016004c2548089025e04c4325960f0c861ac403596d30c961954106877f0cba285c519898f07a605c44d94a17884e08341f285bb0faa1f44a4f89a903ea26cc50b817114962554b758a670b7a28e250bc9431356299cb7585bd133126ce86490a905863eba4d4ca41133e281c0b8831b21910e3e53496f9126d0e16b708a1707ae28ca1a7c34f070a51e48644385871e0e148ae434fa33e0e1486c427188c2002c108801304260064138843f2dbe108401282330d9a4ae406c4271869e09c41088013042611e44d4434f84e226cc1a7843913de190c32a87652da22912542c20f041a5a1a522c439139210f43e789e52dee5b3c1ef9086869f09c41a789b38422004c10989a9884206d44d98232869f10f421c8271069e26cc3218655041a1d944d48a45150a0b143cb8fbc950b1b341068797261d291610682c9058e1e5c89149a993520b2416391309367002c00c813101a126a67e382c51fb109c61a78a45087211e4a708e6f135210e423c94e11cde190c32a8765087a083c005820d003209c479f89b301a207e454297010f9e28ba737c6430caa1d94107820d135e5b4479f4271841e083416482c704e126ce107820d13660b14243826b1f7126ce107820d1f963ba41338fba935310f421c8423001600644a389c31e0e18140688911296e5aec4148905128e18144d9800b003a08340b289a8948b0d3c321820f04221954109820d084211ec0db81b52e0a38740fc8a4507da0fbc3b28e6f0f5e5c045178a4b1356187c3ca96b3029a25ea737c01d036a002c0b2820d1d7239bc74c82c52d9d291652289c29e9b282c517874f1561282e3a6874b143d0d3e012925714160d3a79dc26f1e753cfe79f8f4d22ce099c7ad515581ea0c3a88cd11904de4552888d13d23320b0c7f2434f887a10e41a784792e0e0f6c79ac01d0016059479a82172d9e41ea79ac20d226909c679a848704e24442542c479087a10e4107820d150a0f6c84ec4871e133d3c133915c950b083c1068a85090e09ac1418f32950b00740058165041e085c13182792d9e3c221a7d1bf213a10f421c86430caa11e43b2834e9207181448187b2869f583c03594772e0e0d3cb84893f158e02142fc8a85029a39742db83df2a595c26b079707069e1f3cb84434f8ca2190c0058013041a5bdc0fc80890d5e053437c834eae131814b8089032c695c1e48e8a2f03f21f3c511434fa106428c1a79068a8ef24244bd81f90f9e25ba8dfc20f041a46fc84ec91113863c1e0fc8a458f9e26f2505c02524ae10f421c842300160074106801902160344505909d02ca3c1ca3b96bb128e26cc4e189af0a5a18140a68829120a11e45225477a13a083c10691bf88f20a82783c01d00160594107820d064e5b3c0388f0704c63c2284ec10b0016004c043909d08f2583a84eca0b087a10e410691bf023a450416186430016007432a81652d9e1d94b68909ca37f002c00c810b01a21944321801301121abc37c8fee941746fc21e800b0032042c0688439041e0834505847929c251dc7dd8fcb1f9e09944a389b313860d3ca975477a9c2083c10696bb0c92046c7a78f3504ca3d02505c4791416042ca3b4a0b8ca2190c37c800b0216004c505960ea37f10e4321865508f246643b28797237d5c160058013003206d40688232ae070844109843b2cda59a4210570194461d3456356ff8dea1124b364f4d84f2098c7a6403f8876002c108820d003200fcb3656fd829a259ab7dc6f72cd95be619489eaadef002c00e81f702c95bd649b80e314195bce0e981faade31d241ab56ef80e23c6a4a8c14f02a22542b76cf0f211212bc84556e980160064a2794db01a925864a480ab12c15b9e005801901a2584cafd5621ac4228cab72c9592c22296ab70c3c507962862b6fc1b50896495ab69c20f0426119c1d9563980e658e2b68c9c90e9a27bab67c9c9029a2522b5dc9af014e251ab40c7d50f9e29baa58c3372961593e1e0965a8d971b5c3e5840d082e1efc2f286ca9f273a8c9584f018eee1f12771c3c12c9d043608696811dc63c0408c8f92ad53017403288eca9ab06e40dd8021152a))) (q (ReplayFast.packedGroup 6 0x59c1be87d1088a24fa498c1e703d624c24f0c7d51391267e30a95aa9317114c227898a932b0c6c71c4985939204240f083bf13c224344c087d50fa2267c4d589a503ea182c54695ab293e250c4ca898508a238e2546c31b15192a862de862c951b2614a4f89a494971cac1524a218b7a4daa4f0ca2113c128e63e8893e944327240848a211392391c5634a2183ea1f44723893e93c327240f083bf04e2004c00e81ff13c20fac0c48a211453181c32586550fa24b3c4f78a4b159a05c4a4f862d142616f418d877f157a1dbc86c4a2180160074109820d02ce0df421184451f761f445258ab1143b05c463b49e184e227240f083bf07ea27844a88a17143a16d49648aa0943b07841df89c912a2285c1cf827107ea4b244a8801d00160594107820d144225ac5508a670e9e01ac85082a50b8e1abc55c4a178b5645aa4f0c9c9073e0074005816504e207fc22981e1077e48bc1c58a1712d65a1491589751102527c23a831b12990e2eb67838b22d6278250bd22f0c0e28740a6879d142d287651096850fa220b45178a29104256ac71f8a1c942f48bc3038453041e08348b58a17035a01ac1528a391042220c23a831b1572527c5014a39a45e181c32586431c7e56440e08a8d157a028ca8b95ab0d61285e40b88211c7e56445468abd2b562ae24e4c10903c20efc138800b0026007410689cd124227244c78a1714c607d44ac843314720fac50c8165029a3ae49178a5f031605cc2d5905520a606a41619565102d3ae64ac8a5b2dca1d3c41188b32b9528e6219898f077e004c00e8a3307ea06240b88a3914b631de2da96b4947328cc0b886071472051474f8a3d9466297cb1094c925e128e6519864b0caa084c106837d245e11143bf8a5f2c4229bc3b7882d0c0a436485b882105865a2a50bc623142e07fa4f5c2fd05f245824e4c3bf041e084c10681ef03ce298c4ac85b913920fac2328a19056e053441188190fca06b40d487cf00d605bc53782a5077a1a743b687a50e9e296c534861101b61cac3dc49c9836e0fd415f84452d012666107821108d245521cfc425084e2722084c10b03c209c41cf8eb9002a04241b689eb03f626643e88e4713dd2666138810b13d607ec0b083bf06da0514b8282111472113c4808881110a48ac40c835d08d6391c51e89991d1e27fa51ec7d10b6a06a40b889aa94731f447238a4a93d70d940859705057d25ee05381c08213042cb82897b1d72111492b844d042608341be875f002a07841cf83bf04e2002c009801913d6272c51c8e291102220c915882129c6255430c81d101aa0afc101898b2d0a28f426d846b2dd60424a5949eb82165c144bd8eb9088a495c00a82710016006463b861903a2028c06a89eb1d0b536c1c749eb889a11143ea947529b6057436689eb03d6109c23589a5141a05c47a54c7782165c14138838c92f731dc00a81e11d720e7c08583bf04e2192c005865500323a147e389ef14960ca47e5820501a225ec0538fd70b7a1dfc55e876f1fb53f2e0f083bf002a0e7c7e38a4b13de2404440922b1d72113c3ea8fb902ba07aca4f89ab1d1e284a7e3c7d100293a163218655042608343b1837d08863a143e889ee9d0b3a14410888312021f445254e859d0a37bc7ddc7d112f53a164b38e8515613c1e2da89dc98ef09c408597051d72005463b8f070b32190c32a8213041a18b4305876306fa10344fc4fb98fa22b327d7c4cf053e13327cbc64b0c86083c0058013041a022435882a49e63110cb4f4f07821608141018443057d31de75c810b04e2084c1068c77040a0574221837d0ebe5a02774c5ab157931de303879d8b3218b21c6c2bf03f50e2e2d589e0857f11b492b401583c23ae41cf810b04e2002c00c89cd1e0e298c00a85990b6a16ac52d8a5f0a5e0afc91792770e921d7c06a8a5514de3a9c05586d12a5e256215fc52f0c0e1e7200ac27102165c145198211002a0afc774898e857f05141df821108ae05c40d488152456075407189f508d60d7200ac271021628cc7838a63139a0efc107800b041a006400a8a5b18ee07ac0688959035e10cc053814f2d6a37bc7cb8f991c5a3e6c1c6838b0fce0afa63bc2711466042c3218013003a1954109820d255607ec0c4898f088607440b8837d0ec65b7c138898f0216004c00c846b2dd227d4084838f287100561388a33139a042c00582110026007400c8f3103f606244c7817118ee11ac4fa810900293cc6138810b2e0a3c1c531864b04221954109846d08420d9c91790c69e0f002c10880130032188c102820308da31da774c46d06b93ae61cf81e104e20fd2563c7d50fa22b1a50bce472d010e7e50b8467271a0e7a50bc1e107d6285c75c8ee8943f41847cd82c920ed25464a896fd143d3ae675c878313653ba650b878313d526ce08586510c96190c005801d0caa00643ea8a29158207ac068816512ea029c4d94eb9821609c41088a45ac564a041c74a1784e2042c0fd84672dbe27e63e8938d1599274e3e889aa936705347cd434f88d6083c108934883c3583c13881e1069e293c357839f84e229a21a7c3e503c20d3ca70960f04c2192c321820f073e042c0428131025e1ac44d9831b29ea27e24d9c20f041a45747e7930f204e024c395817723350e7ea70960f04e2002c00980890d5e0e3c8c7434fac1e274c35789ea83c3) (q (ReplayFast.packedGroup 6 0x42422482bf002a042cb6f81fc824f187c736410984e200540858205040611b4b6f40158216004c30581e32dbe112c093944f2dd207440f5801508c63b1c4a4401583c6112c093810b0c16513c0f596e903a2005423783e5293e271c763810b002604242b08954929304242b0810c824f078cb6f846b024d24fe24b946a824f078c0f581e32dbe119c00a801d002606240858ec7024e269450681712dea0c8c804438f87f209ca1c6c36d07e900560f181f703c6112c0858e47002a5ba4534401583c6112c305810b00160844009820d03a207dc17089cd002a021c4da807107ce0c9c9b78f4e83c7078c1c68a6902165b9c4a4438d82165b9c4a496a303c6256408596e7071a515c52a944f139a38fc41288a30c060e3c30586430caa1efc3de86cd0ed23efcb62862d149e154428d955e871b042cb7384451292042c1c6438f927e25820f1c1e3081a4e341c741e3871e513c237810b2dce3efc92b810908de042c005801303f6021c234846503c6271c1f2895587f242aa4a6c00b002602242638514871f042cb73894d08de192c32194f3057e112422281090d660fec4d98a8481a7002c00c894d071e5bfc069494d842208344a4838f08920b824a4c211041a10fc1708270928710a430181c49213269446f8ab886cf084c106844106e9064e1a5819306ce28841c2c6430016007432a820d02ce4cf21b3c193069611bc1b392c907090d9e321800b003a19543b28165245e3d344844193869611bc96483f506964b24005801d042608344a18a2102ce0d9c1be819327c9250e321865514421d8a49fc0a70152275a498c64b0caa24b6993949727190d2e3e8834a923f0074005816704260834206846706fa0e141fa8a0b121325448434367842608349cc434b869628bc1ec8abd1f763ba40a6916b06cd1e76295935c86972af47dd834b08820afc4d5879d121229b440f4909953a180c2148211041a071c05182e08f3b0d2c2208211041a1e7406382e08f3b11bc1a58441071b0afc0fd434b93de0d2c55e8fbb08523ee41f2949f1426114423a888124565a141b3c9ab08da27e21a5c31b159a527c509428b80ea0a2a0f0c1930696078413886430caa24241c6819303ea079c1a581e104e20fac1b6836705de1e745198a63131e29542dc817108ae17d45bf8519149e29a448ec6af2a611e761c6819303ea1e7456349158c3e4b1a3cec20f041a0e340f0834b06ce064c1b6861903a204c4152812d0ebe079c1f582ef03ea09c4328864328ea1bec3578e6f0b9600740098189073e2be43ea88f2873f16e46f4438b863611d20c9c38d06960784138864b0c86004c00e865503261d943b183eb06ce0e2c0e981ff03120e7c51981711442297c94d876f21ed1c669158a212c410e7e32186550ec628a43b2438b87160afc4c7438b93a607bc56342bf836e0afa0c9c1e10016007448a879d03260fac0b2838b1302250c4c4814d151a41c21c5c79d03c2064c1f5839f123e24541a58749077e0e2c00e80130316119c1078213041a0ef43b687cb123a0c6c38c968502e616ac41788190fca06acb1487a48e332ae438c8a02923b114c23a888124565a149c68ab88327247c3ce8915069607844c583bf04e20fd41b3875f0326250c4aa896712d623c60b8954483270074009819304e2262cb65891d11e2260248fc79d122a0d2c0f083bf04e2004c00e81ff12520fac1b3875f13160624b65891d1302250c478ca8d11e12476366802524ae24744a4895502e211ac4a6831b21952476214892d123e11ac48e492d93962774783892c923f0c6c478491d93e628744ff48f1885238e423a88831042538c55594db15111e7648a838d0696078413889cd03fe182c3ce81ff12b210cc4c783bf0c96190c107800b0422004c00e8655042608344988a190ed20fd40b2814d11e227d445b846329aa04bc0968fb7054a1edc50f909f293e170c36948f192b228640a6860b08661d2422c88f1123a24a448f4931877e0fac3af8a3314b624b60b896b49253190c32a8a210ed1247e3b6819114792476107820d0f4a1a74152806b14ce06b452d8815154248ac46f8a5e91e31164219801311de23c4915882111be50b471f81c114be296c52a80a3046615aa48ac38d036e0d2c0f08271057e11b41b387c907ea0ea4486c0f703c923ce4f2831b140d0e361a581e104e25c144798367071a04241388921147209c4084892103c223cc1f5891f089e0d2c1b3836d122a109cb8283bf001600643af8619125207442da80d51d0a11d4440922b057e247c009801d040624340c481711d12433c49685c12dd23e5a479c27106960784321865511e624263b283f508ce5b7a479c10906960784484800b0032034448e891504e22484b8286430422007432a8213041a07ec0b2814d0eca0fd423284210f6e287cb15949f071d0d2e08481e1077e002c108801d003227244c289e1126224fc1cf834b01a2242448e814d02ca23cc2289283123123ce0d7891504e208441068a4508ea3e6c8308e6120f22204160942086970e7c005801d041a07bc4cc89e5144625bc0b28a07029a06bc228831b055e4184730907908ea0d2c479493f821226144f08931139207841df83eb127e07bc4cc89e512de281c213831b1482220c41094e3154a4b3c563493f95621f44967893e9563002c00e8213041a) (ReplayFast.packedGroup 6 0x2c0f0801504c25bac0f1803f07c609c410892cf12fe16d48ca827507f107860f0800b03c609c400a8261041e08441068213090a0fec1fc8445279e09d2109c01504c2192c3218e9a83c3002c0f18193841e083400a8e1d04e2002c130821107ce121c084c3fb07f2111413a403f84e200541a788f30faa563a005ce9f0015006613582771e65002e00c803f158e002c537820f002a083424282610c96190c35b8a6d0212261452d83e70e9616d48f1400b802a09840058013032611cc4b381f5010d00fe00a82611cc20fe496489308033005413081e1128e078401f8ac7144200620f0c9311cc10066005801d003205aa01fc03f002a09843258643041e08345638213090a0a8c0848a6d1e9a07848984213802a098410942a3802a083c106848502120dea109c3f90752064201fc03f2a62398201fc03f04260054130864b0c861adc26583e7090d084e00a82610c96190c109820d02122b1c35b8a6d0b8226141fd834b08860df201fd1a5007e04243ca907882130054130864b0c86195408441e1802a083c8b38265233904265638a6d0ec5034e0cc81a31e3d00fe3ca801504c2192c3218655158e29b43b1819921ad005648480151222078438c81e313c9005648881e1007e00540f180d303ea24da069c03f0c1618b448881e1007e5bfc106821108920b84afd81ef03c62554069966d0d9a009410995ed0546192c321820f02620a94358860b0f7a0d9c1f592cf077e113405185c1123e2a5c4ba8603085204221b3c6430caa28bc3b442a383ee07e4b73403f92220784151838503ee00fa151c911041e083415182a106ce3982151c91103c218dc15186510c86111c06796fa854718dc09882a3032625441b3c47712910a8e488864b0c86083c10682a30d62132c26483670c6f3a5c73043678c862444106895503c2194410883670c6e57ec37b90208c6f190c32a876512220784005801d019e289c49443678c96190c488820d12aa078432882110caa48a41b386f70396064c4a881f11d4218dc3b540d381a6242648881e108762604b3640d39222078438c801503c611244f2966d0d9a009492b846b01a607d448c892081a724440f087190892078c15f820d04220b84051966d0d9a584c54b820f01a604c44aa82a5077e192c32186b1004a495c22689e51cda5bac2e185c1123e25d4301966f103e48ac484491f92b2263c52d814f14791c6656383859cc2253453783852d46256448881e10422083415f966d05c2263c36680a3004a54bc29692571cda1d2440f8719123d0e164a6834f13ea24440f08211041a06d40fa81eb088e18341c28921131e59b41708e6d0c5a113407181cb146616644da817107a601aca9e81d4929b0d3c48881e10ca2192c32182110caa08340c98e3b158206d4223860d0c6e59b4170862d039626d438b894c936b39b43258643041e084432a8213041a0a8415283f50e560df43e287630b7a48c24d8c6af29c926be1d885c691e723cc531497f8faa2a924a8c921002a3982494c6430caa1d94005801d02ca25447a69092922325fc4da89291d72270c00a891103de26f24bfc92904e210ec15f492992523a7c4da4947a5920fe2494c97f08a63b1c7748947085226f44e0949f03c626c44d7831b07ca11d471c8881136e48aca6d899f2d0a111449489ba9dd33b1c4de801503ea2442763c9c31d733a7c3e889b49d3f0844106827108760b8c4c0c6cd004a260201fc1f9007d3a5e108820d271609c2742c4450ed12b060fa819294d30f54b2949e594d21f544f24a918852493ca7149e58c8619443258655158125be4b789e51c722a424dec7d513793a0605793eb1c7d0e3e130864b0c86083c10686b3071d39be2de901a9cdb119c92b4e619f7229a21c2c1b5088e495a00cc6430016004c32a80190ec6512c1c24e3b83d6064a64ec71725092f1e220827496cb11a4af64ac7ad022b1c5314487841e083424389671e112b3639a86c10e6d0ebe1d783ab08412af609b80490fad000e024809300052ae619f948e9563198c1628e3a955714c41114a9d91da235c2c84a8d8c222a12544c44b2ce52a1633486670f7129b630396c50d6d063e0048005031d297e01a914894ab42040ca8f62949f118c20d83412cf920fe41f8fd4909706dc4254695857e1a52478c45711e129162ff8e968393180c0e44a398bce18b212dc48f04b528be30396c4945b01149a1438984260e22514c72b24bd287e0198c9c943316f49f14a13887656b2506c6071d3d282e14996ac94071854ab949ff8cd24c52017c351005d27e620b92bc86cb390c5e341cd86ca073404749f3885a588a1c1c3ff07051a860dc86a093df084c5b249e1888e4fd234ac1b72765096e34a825a93bb39dc89942cf884a0b3a4ebc3d32845274e1e992f0939b002cad249cb88b640ba4e4c4572a69271e2248e809367119c9bb49ab8ad622540dc84a3016e4b6a4d2d5c10f91266621f84611311262e29785bf2b452626b0e92c085734adc39482b91d45078e22481e2930b296c5378643041e195410684cb0ec61d2c79f49818422084c230842092332464191893692d7111c5164967841e08344b0c48704c609e47a149558c96190cb0794e1010a1ac24a4d70304e115861e083372c99078e375966c8213493c0e340158212112415f810b002a078c230820283c7)))) (q (q (ReplayFast.packedGroup 6 0x2a04543944f13a9202e039847d025212fc44c880a9d37016c0444e979132228273bc4f115072a0c29f4e6d8c42270495d9684953b10a41eb924f1cb929b620c84130f29267655985b30fd1266e23587948fd3266c4be41dd8fd207bc0ee499b90ea2aca0eec7e914da07740fa8a2f128a266c54e899d1c3b167c43a4a9d83ba29b42e096eb12a71f444d647e983ba39b43f489532dd626b40f5897c92a71fa473689532dd625024a9c7e92dd61fa4736862d0c12181c54f8a9d15651fa62cc85c312a61fa24c3c74f26b9254e53681dd10ea266c3c18aac90eb120443a490f890224ac43ac5ff029e5b54a7147e99cda07743f48e1d121d1fa62e185c10b3229b40ee848108fa1fa44a2899d135a0f9422589e50f2a2634226846b02ea1dbc4c3857506462314444887508ea0ffc4eb47e983d625a44be83e508da182c3ca89c7084611144a5895306521d3c0a88545117222243f4947308e939b63e88a6c9c3b07ac4854b6f933222f42b84ac7914613da536cac716de256c70e96eb14e229b4730d36b14b938ee3028481029e5b547174e1d958e2dbc4ad84810b3217042e18a6114ba359e2ff814f0a8222e440e882913a638bca168a3514e2108c4f24b6f83ba2b1c0f58990958f4b040ee81f115831c5c4d34aa5a88e50b2551c481146529b63028a96947f22ec4574a238326248a4ffc44b0f29250e23f94cb0c06505a0eec1dd0c16288a0eeca3f03ba250c517848110b629b4551896d0bfa27fa536c7a714c625a43028a6c94c718840d8848108fe1684a638a62947f0774316849711da28fc09794fa952f12044ffc14f152e38ba4a1c1dd090227fc55f862d144217c4304860d15662a7c4be814f153a25040fc8a71152e250a54ec14f0be21204acd8a97904622cc2da854093ff077431686210be2181c55985a1138227fc45e4a798c425a142d5882f117e2702537c77b265129b60d8848108fe18842d5887914c722f44e04a5f83ea248a52dc90b27fe49cc4a74a3f892e18b493992c90bc62a7251ec6050c02258a511c1dd0c592816240847d02f215c446288351d11270e3b7845702f2244a0eec5c30b82166424081dd1162270c31089c1118a20d4b428a051446064c513895b0bfe28ce0a78540944f18844e088c5106a112c3ca844d11bd288e50285c10b86077445889c30b3218844e088c5106a5a140c98a5c940b17042e181dd1162270c2cc86211382231441a968513fe28145598a5d0c0a281e0fb8968940b06c4240847f298e17fc53881f712f927fe31089c1118a20d40d88999080e237a4e1c59909022a8c4e18abf13bb1d2c2fe853e938727742fd85ff151e25b422594db157507762e185c10b3220b445e81dd0b9a270455185fd0bfe27fc55f41dd905a170c2e089c30c422a8c0ee8abf0fa22984497d5b9157507764ee8193117249cc5308829140a538c229896d089607d43ca892f08ce038c0ee8a3e938722f441685990362270455189c3157e277445c882903262984a7189ffa58e25b451f89f588962796233879493bb1664240853f0a821d240a78e4712d9270e240847f0f4e1d2ca1385e09383120423e81730ae126f61f493c2937701c41ed81ac8a9310e497a45458a8a173c2a4462f8c5e44624dbc95d14f126d616a828081f703ec0f249b38d1a14524d5cb470fa22dba4d4c2b1081e0cfc1719255007200824d2ce5d2ac252c24ccc47f090221e24c7c463293126261b3851327e2261632e89818e4659fa4bfc6dd021125d603088f492df0ddc9e1483facce20fa1d4c6690e760ea44ff876907ea259e308892892b300dcb0c816692ab199c35b49518e2e56ca2b4c461087e185400545658ad2159486e494d9ebe473c0d1907c929325240a6815117b125265db814f1acd24de36095c684830bcc0258240851f0a3c52f49318cda1b0c084400b80162622494c00b1331248600589a48573002c15c491f801626aa48cc00b1f25244600592269213002c8b448f380165702455c00b28bd1e5600594c4816f002c05b400d801600323b1c00b28a11c8600589dc8e33002ca1e470f80164b8a36cc00b2875195e0059354874f002c1d3416d801605b232ac00b2c8119460058ede8c97002c39046438016506a31bc00b27ed121e0058e7687e7002c9db438f801626ca1c2c00b26590d9e005930281f7002c07d434f80163a8a1a5c00b25f50afe00594f08547002c76d427780164b12138c00b0e1d09ae005929e8427002c932421180161b62107c00b24b905660058158841b002c92441e3801648e20f0c00b232d064e00588aa82d3002c0b441098016195a010c00b004100fe9af87bc803b103c3db8746802b04c4170401381ee0812005c013007e0054130937b0466007474f800b0c96190c1078211041a1acc0848484807f00fc107820d002a387400e8e9f04c208441c78193178e0fea01fc01d002a09843258643041e08343598484803b002c0f18271003a078401f8213002a0f9c130821114c616e48ca8eb50211084e00581e12dd500fe00581e303c25bac01f401d83c2002c00e84450896078c138801504c20f8c3ea83fb1e6a5bac511401d8faa0784005801d08a25bac1a78a06803b005413087d507c6002ca6d81e103c609c4328864b0c86004c00e86552dd60d3c15f803f246a25bc0da82131cda0fcc0c489a88427) (q (ReplayFast.packedGroup 6 0x12fe48d86010b7a16644e2880b12be1fa454584bf112e22c44ee89fa8fd3257c405891b0c0216f42cc87e9097e225c44f8a0708fe02a430184f28fd3202c48d86010b3222643f488b503ee27744ce897c8fd3257c40586010b321fa24afc80b138a246c30085bd0b32077453a8a771132257c54348998bf6246c3008599090211fc72496c90d9a1d2473b480b938a07744058a810a362a62405c1dd0c0216f44e2880b1236280444c851b153e07dca27896313b22774a2389789133271448d86010b320774240847f14ea2a1c44c85fb1c925b2405586cd0e922a0c27b4a0183ba18042de89c51016246c2cc8a0112bf38ec0fb895e9403077430085bd138a202c48d85990a3638ec4fdc1f712c5202e4058a8a938b246c30085bd138a27c6adc8aac938b18042cc89531c76254c4ee88b910522074300859913f6053cb088979148a57445678a3113e2028ca8089c493f722e4414895312365a5cb09897913d927762ff86010b322a8a4cec48113b9254e4a9891b132f56e44bb495383ee246e30085bd0b3216c40ee8a5114ba246c4a98a7114d6265c491851b1c76295c4ad81eb1295265e2d886010b7a29744a98a710bfa1664240874b0a7e22e441481f51c5e256a4a9c91b0c0216c42de8a5d0b3212044cb892303ea254c4ad49978b620774528851b14ae0cc4535491b933a00142d886010b7a29740ee8a510b32246c538899712b607d449180731eda278e9bc93911d3126762d886010b7a29740ee8a510b3211f448d8a71132e256c0fa892300e6479c7b684a30111265e2d8848112a717fc0a78541117220a44bc89cf289e29aa48dc5b103ba294424085fd0e9614fc45a88b9113620a425f8e2f14be256a3c8c48108fe17fc3c889788c0316c448d860112a63982300c91b0b62180480d8a568c03246c2d896eb14e20774528851b0c02248c0fa895b14422a5c52e49938b620774528847f03d6256c30180a9097e3a5c27949538b62077452885b323e9246e4a981f903ee077448d89932b7224e24c9c51b2b722a0248dc19309ce246cadc8acf127225dc23f96d89307178c3164953a03656e454c494383323c3a48dca3d12fa180c54f489d890211f45b745458e9e151243ad56b0d611f8e22289e48b6307743f185b114ea182454088750b3222742de8a7b14f2212c4c9489d890229dc78486e925721ee4a3a84450e92257c9ae8a1a90eb07742d887e3203629d22d8c875113a16c448d833112a5246e43a85b1134d21d644e81eb10ea18ac48d81dd10ea18ac425889c9237246c3b18eb4913b16c43f189970f062a6243ac5b10fc6406c4cb81eb130618b22d8c7e3113a16c44f1936b151516c63f1889d153216c43e88a9f12862a3c43a8edf12c5250e47893a3146d227644e89430216074c4a5c4db24e652fc94a489d9286042c26d860903ba1f4480d8acf113a49cc5369613141e39ac2e3847d2706468244ec599144222724a1c9fb14023a7c4a5891b1286288455d494b9d3e27ec26d860903a607743e8901b133a16f44a5499d866226724a5c5c71296536c37484130aa21ee274fc599203528060e9846f03f627ee0fa893906623c1a4f1c5990fc62a2c2de89e293071f8c303860913062a2c43a896293c739b454749df8ad6247c4eac0f31529260e0ee86070c1229d42d98a8a92db2afc2d48a86929f4fbc3b5489d9cda2aea3f4c89b097d1f8e3f1885b113a181c3f4489d913a0774540891b955a16cc74f489d8fc618b4306889d14425bac3c1846f03f6277c2da8eb8913b1f8c0ee8717264e238431695270d2e52aa3f4c62d0fc71fa44a789d5289e1eb4a4f87e30b3207742e392cf113a246c0f7896d13c639b44c1496d8c0611fc0578e3f104a228c27b86cd02d9227630181dd113a22644fd8a1b0636114454e491b9236245c1f2845113291fa64a787e90fc616644b649d58fc6253c3f4859913aa25b64b68e6d0f0625124eac1dd0fc616644ea8e6d0fa226b454381ef113a25024eac7d1157d26664cc93f2929f16643f18abb03ba2a043f48977113a24e44a1c1ef1cda269a44ec51b128512fe23e8073097d1fa63f1859909ce1fa444e949f03ea07ac3e8894b289e391ca3a85550eaa3a6410987172b3a4c9c34b809c92972afc73689ac921f11f48f8879323d522763f18599157639b44ea47e98fc607742e347e39d8e28042de859903ba527c3f1890f0fd2250c43a880b8a3629da3f4c1dd12be253c3e8851b06461fa4405944f0156252a3f1c59914023b1c76f8f070fc64b2423781dd08fa0f9478480730a3612fc44e881d2c720514798969f07ea10348e685810f913c263e88a869e0f1f444a047e38e2e18340da949f03ba11f406d87c50b0a16042be90ed0bde1f8c28a9089280606547b54ee9aa3a1f1276fce4728ea19b476dc6d711e64c9a763ca010b7a16640ee848108fa2a045568eb512723a7c03985fb1c8e146c3a484bf0a7e22c444b4a018b7a166450081f51d3d28062de859913be17ec50084812592527c0fa8957129e113c1e687d10fd2182ca27894b084e0c6c23a8883116214fc3a48a3b8e2e4c8c3de4a018b3221d24efcec72592527c1f28a3b1402113c3e88ab3289e26544ef4ec783ea25a275cc7d10fd13a7e74f8976921f243c4854eb58fa22b3a751d1510a813a7e43a8aac93ab07ac4d3489983ba) (ReplayFast.packedGroup 6 0x2a9c0af8ab50b4207742f08a650002127c55385ff02be2ad42408635144a053c2a088af117616c400f8a428c6b000424089868bc3077424f8aa702be2ad470e80008b631dbc240847d0b5605d42ba45478c221ef43dc840f0dde1b741a7891925fa192a24fc1dd0b622b24308849f14762b0a27bc4670ee61f3224fc1dd0b622b244b38a650ebe1d6c3aa8a2512122b0c0ee815f156a1e0c3e2838f13421db448d42cf8a6a490a0afc15f03ba1f243e28415081a11842358a6514120b3c0ee85b115921ef42f186150e8e2a4c3dd800103ba16c456486cd1d02279c3788908859f07741678aa70002057c3e4846114ca4b2452187c50b622b243a48ee30c862892167c1dd02be1f2420c840d0f8a16c4564852f0c221b1c36c871115850afe3e58e95081a0afc2f786c30f7d057e0ee877b14861ddc2d88ac9000211fc1678aa70bfe127c38e88f302be2894222959f041e22ac4f387bb0c2a10cc3668a93015e13dc7e288a482bf00042ff842f066e1d3c1e3815328b2057a25fc337078e484a24fc1dd059e2a9c0ee85b115924b04532877b14861dc43bb80010f962b0c20682130d961eec47987490eba3b8c51242cf8ee21ddc0ee85b11592184416782130f7210f60f082d38e161b2a167c1dd1585075e754852f106a19720afc0010902054c2a3400183ba075c2f080010b6a2a9a006c497278100060ee85e103ae00042d58ab4800317840ee852f03ae16642dd8a7d14de07742f08889134206c40eb85bb14fa25c40da86130a5e17bc2cc8a4308ae05c41e98001087a24a42308ac90f4e00340a28161144a0cdc3a6843106ae217c435887729620ab43b6842105a6163c24f9288801b17840ee89710c26075c2dd94cd14f900062f081dd111225c45328001124e1f4456484bf03ba178452183d303ae16ec53e859907ea125c0ee847d129a04c4101400183ba178444489a114ca290c1e9817103ae16ec53e89710a5e1664000863508fa057c0b08a2507ea22740ac849f0b1e50fc0e5876d00ae018c0068fdf059e3d7c8b6903705e64bba44ec00f250e436a444c5e103ba075c2dd8a7d12e206d4309852f0bde222444e49278bc207744b88e990fa22b2244ec1d70b3217840ee85bb113a29f2491c26b03c9246eb278a4281971a2c48586b2817702ec0658020922f16b452e490b8cd2199c54448b589461642444c4e31111227624b943e9113184c0c18159299917862dc81d68af304b431b44bf8a5e184c3af81610abd0ae69a7859683af15e40eb81dd0bc212fc5648ab503ba0ae456145fb8b7e4ca215cc1dd0c3224a4532844b0902536ca7f8899293e0ae44f38e4725922a9c50484270e92290c18d853f079a22e44448a40897f1f542f085fb097e29c22fdc5fb0af21864a3a8e47125219b476d81d8913351d472386d703c221e63888f00906b14342cb45fb83ae178455f85fb0faa29822fdc5790be7186449445e18f9e16c60ee85b10fa229922d8c1dd2b722b0a2bcc579132e256a2bcc1dd0faa25c215cc1dd05722a9c2fd8a92897f56e456742b98be617d454541d98faa29aa0ebc4bf0bc20ae44b481d703b2256a0ebc1d702e60ae40ba816f03ba11bc102810b0af10ae62f081d7057222642f081d7057205cc0ee8203021616c215cc17310f1075e2f084bf03ae0ae441a887983d221e241ac4bf0bc2077441a810b040622663ea889887070e0c1ca48998f0629aa41ac1d7057216c63ea85b0857325a40ec87d512b507664b387cf12f9075e23e84810c3a15c44628835036239b40ec8e89080e22742f885f50bee075c4ad89630ad225f20ebc1d714ba2a2c2b48ab283af076422c81d701ba0ae44948a15251e2a7a15cca71146a27dc52b844b14060ae22f0c1dd12e207742f089a103ce24cc0ee884b8f06013a2f0c1dd1cda18844e08a65118a07cc41a89331d2249cc50445b1913226422bcc9451216255c07b8370897f12fc2bc84bf128a1e0c4bb45798af216c42f081dd13421f4c4d395b9132117862f087d30f06212a44cc1e71245212e0f48a6a8bc307743c18ac28b6326b40ee8ac903d21f5453845a9847a0e5a2bcc5790be61874240847d1c8e51d408887490cda14fc45788bb0ae205d41c7898c8af3077408889a08a8b05442a244bf83ba120423f81b11cda18840b989c114c6231445f883503b2101c2f085f30bf625c45328ac9152610f4a6d81f3009e24ca0eec5790b5212fc2d88a6103ba29442ce84811096359c4ad484b8b5212fc2d88a6103ba29442ce81eb1322298c5138a708b5316c42bc8899132216c42bc81ef1246297430381dd14a216a428d8a57109629aa2d4c5b103ba15e452884bf14c216a40f7892300e606dc52e899314ae136c111853313124a540188f6c913312fc2d8857914c218840ee8a510b522704462883511be116493989f68af307dc0f8857910f356e44d3480b890211f44cc4579aaf21db40c984bf03ba12042bc8abf12da05cc489845924e628522bcc4bf0af224ba3f4c6f3264115e60fc95790eda18843d381b1090211f423f81730af222f44628879106a181452d460182e6244a25fc91b03f2254c3f48603097e18042de85990b621204495814f0a8222e44148e2f144625023f4c953097e18042de859909021fa4493892b0bfe053c2a088b9105238bc4bc89412c26245a3f4c1f91235))) (q (ReplayFast.packedGroup 6 0x22263e78b708fc31f3c63443a39112002c1d18e928f9b0fbcaf043a38c72117c0db81c9087e204c06d86910f9a0ac41d18a128f9b07244e386110c46584c2e282eb12b618e40ee87cd039210fca6b87e12361256e31181c9138e184417585c503ba18e40058bf11026036c348845f036e584c21f877f0e761d0cb50842105b257846d78dff1c1612fc0548d7d1fae0fbc3f049578d1605a235fc34f0d7d254e008800502d525163898734911356e431c400b8c72118431c81c90c32002a3e6c7cd1c25002e21f800a85d716e417547e3890e1a8c39a46398c72120c0e486390c4b51d436b844b0e2e4c9c31283a68c73251431c888903921f8c0fd494f87ae0534a87494d87b237bc909882108064d8a4a2c8890c7207240f584db0c1606dc2f787631026036cb7589c70e821c8c976853b0efe26dc93f8009262d1f8e26d81b50c16391cb75947525a6154437786dd0212171c3d8c4992b7d18e69398dd9111207240ee87b11bfe351c228863917e210a4a658821110611d41ec83cd1afa1f8c6d7463987ca112c08889e518c236bc071838388a20e0a1a4c84d084a114415783492c6d086e06480208433086410d863892832084b38493982a206a2497c6f10dbe0422495c1110405222610188890409249e3ea8dd8911304440e447e19a8e0c8465947b19a8e0c8c6ec46398fc218e20e4c8890ef61ec44a581c91c2d22260e488888f6307240ee892f1bb61ec4191892a8f63072449581c90f62318c0ee892f1bb6038c229892708ce36c41e5838382e20c0e1c181d50eda20c491587c510aa220438183028707114c1e5817103aa20c4417922b10aa21bc44083828f6349cc0e481dd125e376c7008d4908a21ec45f9842929962084441893387ca11d2497c1c9125d246e38d873312361cd2497c461124d24ae9398d48924f4e3470b49178fae20da457c34f1025212e0de81fa8003000455e40038002000a3ebc0010fad18e600086388fb300043ec47e180021f823edc0010fb507263e8884b039222ba487d3d703150726adc92730ef607244878609122e28bc93f80a3202a1b34a97874b1c15245e3bd92c10392077448781f10c12318448b838f24fe40543798926922f4b0438e87232af2136c3048ec30e1e2394051852d103e48ac6a389171b5d249eae69049129d0726adc81c892371b34012843b14260ac493c8a49052a1a3c1cd8edc922f115c74741c9a4e6077448784370ef637fc230959703e2207c411922b10c631846a3845901c607540b88daf003e35f40a6874d07be07241ab8d03081210ecaab832129ae32ca487d5b917e1238e2fe87512c690b46157831d05a10e8e1d1927c915f212c2418dd8914b01ccb1f484b8ef607dc42541239e4a048a44ec7492909212e3bd8dd910961ec44a5484b9bb2527c0ee877b0f6230fc6ec8dc71096146c6de8a2f1b9e1d2c38b938d1dd2119c0c68d8d02e20f4c874891d07f1212e0ee8c3f1a46038c38b9327271a119c0c68d8d02e2440c80687c321820bd486647d38cce21d23d8c1eb0ef71dec0ee884b0f611dee44e877b0fa61ec2450c45529611f4e3c187d2913b1ec4444c7831c2d20d6067863086075434181480b864611441578e791c511f4e3e98dd88cf70fbc33d47df9da648c23e6c51d1bfd1ec63bd82028f234d4c15b477b8ef60774adc804e8ef756e43a3c7cf1c2d1b2e0b88b7e8c6b038c22c80710642238a23fc225249a072c11a440784ee26a20eecb69293e2c8c2038b1708fe07745a2447f88fe1f445b5944f16d1101e23f840715c218340fb8b450fa22dac5b4947508961b5c38b932702d218963458734880f10cc0ee8b450fa2114418d8b6b16d21894222932316661c4438583d91c7211d45ad88830dd220842d884068c4b11fc3e88b6b0c162da4a6d87bf16b61b347404601905a20bc3ef886f2c85178622487948b471ec471f447f96ce07743ea8b4488fb40c49634407ac222d820eed5b916d1004e009895c83b314bc30887b90f7e1d6c0afc40d0826248436387ca8003057c2f0847f03ba076423080010ad2204c3b6871d1242101c3658a9903da24e430e851d08f900060008ac10bc100060ec84610bc2077400084818e3a2482000c5e10002101e38b8aba80030764230949b02be187c2d180010bf206bc240880b080e180223ec15f0b4611f22f0d2c103b107760ec863b0c7a077423f853f887e1b620eec15f03ba16b44f881d888ff1b2c31241dd8d9618f4312863b03b210fc36c81dd0002057c2fc848108fe178455686352d421b3433384f1114222cc29f879323ed18d631e86250c76076421f86d9155a083c31a8a2a8c4b18940af41dd82be1b2c0ee86258f9e2b3a0eec63d0c76076421f86d90d96057c3128001035e07742f08aad09ce4b0431a8a2b041e567cb5089ed272a1e44487933f1d9115be37195810add1b2eadc81d88bc307640af8a990f9e2b3c21f86150dde1efa2b7c6e32d4107660af81d90ade4e322d8c61103c21ee22b7c15f0faa1064206815f03b21f3c538846d08ce264451a856f122e168c3088a610f7a1efc95187170eaa3c04498456f82be187ca6d8a57140a29842b7851914a21c5c99384971e021b2ca9381688adf00040af861f0bf218a446888211c7e25444e7447d8002057c2fc848108fa499c2b7449f958e20920afc1dd093e) (q (ReplayFast.packedGroup 6 0x10ec0f481cf25a2295a32cc0550876561c0f48a0489a716b4adc8623043616b421d8123280607a402a8089044e00c417287cd0066147c1d486f10f9e381c5fc8d85015205347d041238b5a10ecad4821b0b5a143409184d10d5a0ea2091c5ad2b72048a1ccd08b032a43ba091c4d305361a242d6821b0876535ca0082610a1a0af42b1851f0d62450432c85d10cce19a4051839905c61eec46b841b291e1aec3f0893f02462b3a35dcf1d06ce008c96c883725ba1aec49fc7cf00e637da35dcf7b1c3e3d22269c21b0b5a10eca6b9401054a08a41d443518afa17bc30d81e906a10e4e21d8ead08f50c162308920843716b421d8623060a57841c98a6b07ee086c83191af075112063e4858509a5086e1c986230b5a10ec18295e1043602340fe893f08ee07942c2881284b7458413491b284370e4c31185ad08760c14af08ab3021a59d40fe84770436096cb0484810e261cdc13b82d91da5120631185ad087657840868ab32cea086c0fe960908ee26d4240849709a11206311851f0c922ad42dc92cf0b963c0a1c9c5ad2b720e4a1d4c46109010e4e1c985ad060a188c21d87cd29ae57840fe847703ca1aec1d4866714350ea60b787c90eda0ea43dd8ab88d772a24b3a843b29ae1aec16f8a8a951359d4ada803109c653a404446bb8876535caf086bb03fa28f650d88cd150d1aee0188a8887270e4cadc85ac8813105c15a8920814310ec14c808305c2105c05081fc872716b4182862308761f34a6b95e1021a07f423b829903ca0b84172816f056a0d043788920868357943e4876d06810c162d695b90e0616b40f492c908c21f243b6843b0e461c741d3830506a32ad456087e1064228f455f43058b5a10ec39184610f921c741d389210eda11ec96481e907de08a456383050d5a1aec2e88667039645043f08acf01c6414482690050f5e0d446c243058b5a07a496484610f921db421d87230e3a0e9c23d83ef158e248411483bf0e061f8456480a3159e1164add80e3024620c4417806b10aa21bc72182a504760c142048392824756ec0718122959f1f3c6a74ac98b5a118421d87c908f60fbc0f492c90eda2b1c8d1903f021e3fa2563c51d18aa390c6b9861f08f929de28f8a7695871f3c7084ac1956a1f8455f8a3d1c86038c5294abf8c3e1f3c31a8d4e84af4b2412b4abd8f7e1eec30894c0957711f46c24a778d7229da55cd5e506831f3c5fc8d4f1b6e0d046c24ab58f9e32e21a0c4551349094e1298341061a10824eec2b108762772559c02511ca101e366938686830d0412a840694871d3c62e439d873a290a556c61125452a9ea6086b294eb17e400d417d972a291465640a183ca05f449184e30141174633385d0927f541453a893e8a93077ca12843b11ae553c02e85492b0e4c24a224aa399722e54acb8ca6953f40e48c981131ec12a3e8d98f810226412a3e1ca8f0f86533a4f6d52903f925deb0289768f871f0c154868b13d92a662978559153202222acc0330ab12a6602b805b287d2a5e2c8859309421dd43904187830e086a547d271151d2a4e24b88ec843725740fe821b039605fe0bf8ab8951f5afc4f6c2a913da0a82545c2a52d724a32502c299140a0b92544c299260129f6997967514f92a1e11482a495074c14ad149dda4c627741714a818b5e2fb2317c62f2252458c13491ba94ff3dfc7fa8119236129f6b0c818894f71284344850e94f31b849894a77a28229dc13f8265230d29de8ec826922dd29d62c684cc94e310c45de4a6f856210eca229262908f18ec4234a6b92ba07f2532d41105c9298eb3a8fc894c301c45304257a4e25224a26825729224f1a415c61f105656ea530d12b0c823cec7994a5f83965a6252ed0991efe065487e4a5b8d12191c31b470785c2295c383416bacba50940b54a5785ce19bc1704a51a5521b82521d441021128f628e8d3c94771f3c6e64a378f9e311251ac2d311e6042438887c48b5b16b43c1888c94631f3c6944a2b8f9e358a512c337029a589a25ec4bd1ed916b62d687d5169116b62d6961314471f5451245ad8c4616b43ea8a250c22271c1014a15889218440ec87bd0dbe07844cbc7231e0116b63ea89931b8a265c51292732b3e286c2d68c4314462852513cd611ba62f5425f8d90944b1f3c6f04997932e2232511c61f1055265e3ea899325264b24088899907ea1c044cb91dc9437036c40987711211285669395bb188516b62d68dd2941f178c7434a09a64e1c5c2c093c0940f121c25093c0870f0e1c57d4a0580624c02500c8f30f8927ee0ad927693ef0c8c1958c7a8e33185438c49f18bee17e45eb495f8892178c29a87bd12be1efa4f6c66b0d61279e1588b6493bb00e497f49d98a0e4e0a4e7c535125d27160dc95f68cf319e456f814d1661270615a82e6936f0f9459c49ad8e2e549a1a1c343291d269e36f93bb151126661f283d3133126861918c1e8e5f1c5c9938f010ee209dc39086ab0e5d2676247898893330f7c6a84997a63e358c3a58d5a932714746e5499187a6322a4c6cae90fa22bd24c4c33907791b8637986e1021125f626d938284d71d2c2a14183a3ee29fc8f340a1830609ac8da80a092ef0d9c29b934f0b2103ee23480fa92e314d42c9496d80663a62174c2b505d125a6003816b1d31258e28b8590843702e410d495f8de21da24adc23d0721) (ReplayFast.packedGroup 6 0x2aec6db4ab9ab7215e2502ca0525812ace2198a6693d316bc4f44aad879e16a2553c51d0b7220aa544c09b24423aba53cc21720c129de3a496a094e3195c6664a6b83da315251ec8a3285528d6055962e940b281405e4a27886e29c2512c6e71d81281621d86e72b5235a41fb49eb825e18da140c28113d640ac17a902480d304cc034820c93db2eac71f8cba93830d9471f8cda926b0f7c49a49b595c638fc58c4993982638fc5c3435d86ba02a40558b9686bb393456b4281a36e4624179904e824724a45498497075203b407992c1259211843e486910ee250044c9809b1252179c21f8ab7025e04b4140812307ed0a061408c6d06ba00f24c9c92f2b3e2adcb5083f7025e19a433882a48a8b16cc2a244d3808e134a067c447019d262e26d8a7892bf14bc4af439d82160e721d4c3a9258125de2178a2492db1104a33495d8b6a1512495ca2315fd0eae1d59656874700341d1492380aa5b0a485c10b156523b61e096b6914b10ccad347638c221d8a1d3c44b074d1ede2288453183115e63ea85788e0f11442298c1e8dab027c15d465785a611142c7820f0bc61eec371821311e6490a2c5c42b08522fa22bcc5791476162c32b85790a321b5232bc4970af2288c38b9221264e23cc35495308b7f195c09681d08b1f111410787bc8af31c1c45287070b164b244c98c431b962d246c8861f0b721464963817107a637044178497103206a40a285791ba614bc30881d90b7e156c2c787b70eee22ac15f4579828a053c0a88bd51ac2391c74c87570eba190c2bc47078f06162c23689931026372c5a485191b8203dc24b81e514362a4c2c28a850999162e3ea87070b16348460a85f52592345422b890a8e0f1f543838cbd0b1628dc22c92c9121620263e78d928e0f4b2447684590e0e372c6c485b902e220245bf47078e0e23b2485c5b90d951c1e2dc85f52592116430f8b7f0c5205c4467922b03b6364438b870691db162c4528c4291bb030c753470781ba145493889eb0e0d2296311871705a61f143e58f01081a0e9c0ff4899ab3e23ca404c5f91b8a22645e6458b8b161e0c5114707a09e46dc28a82f324e246222c5c7d50b15006e2fa801a8b171c1c07b81e70f06286c40980db0cba16142c5858d1012229430894d902d922964ae8a269013111447688aa8f8717942c685108e0f0444949401b815e006a32cc4450eba1eea30dc14f1ab517ee9938771146916de2db88a50b5b17d4404880d113e235427a85d70c5115263118a23080f24ac102439d9cd60ca4662435b84ae3a6a1a0c6571d3108e611c803b00723a6212bc03112d9094e5569430801b49cc00642358562094a0fec025080e5a520c3c5d10e6d032e346858e814300d40198e712aa500362d695b90142095c3118e1b014216b421d800d0f86584c0fe852f0c224b3c3df87bd27ba078425081872bc223742428a77019617ea0c3c43b0c221efc37887bd259e14bc70d847707ee0e742c785970aaa15240c38e9914d507f63e19613001a02842d6843b0c4607f423d95e1082e51d430c8e4713c21bc416f80b926c2121411a8aa683fb1f0c05085ad08ee07f2182c35b06d61eea0fed2c903fa1f2a12dc25b228107f61fb959f07510036050800d1609028631185ad08761c1caf080a1001a07f444484610f961c743e488f30ee21ddc21d94d72c2624bc32c87bb0cd228f2050c7070b5a188c21d834108fe5784b1d843b29ae11843e487cb0e3a0c140fe86ad276a28f415995b501410d0600683412c26222223fc43b08fe1f321a0c5ad087656a431185ad08ee0d040fe85ad001a10ec3e4836f0eee0e9c44443418c46147c2d683ef001a16e421d94d703d207941a0861a910f4f7c2af434182de259c1a047c3801a2222383c5ad001a17cc444461b8b96023c30d4679821224bc4e0467392161ac230dc6792131033e85a80cf0e0d093e9a28e5682471ab4268400da4e6003205ec70b060900362d695b90f86221c09180bd0ce616b40068055049e186c27f48878246584c05e8ab5159e0c840388f508f87048cb1d8673817a02342d695b90ce51aee81681151ea919ce05e81232c262ad4567832109b6188c49f8e21110e172c2dc8f548c371bcc1d445058f9e36da05ec0bd0b5a10eca6b81230c46141430d9305131607f421d90b5019e05ac1f796a72499186e006843b29ae584c0f487cd11ae262c38083a90de608a435686728a0b02f42d681230c46186c9b2850513d9186e05e81230b5a10eca6b86230c364c14a0187c307de386c0fe90b50ad605aa30dc123017a16b431192c10a0b136c70d88870b9610eca6b88d70a1a16441d485e30de625da05ec6230b5a048c23087cb07521bcc114960505ca02f4067892303f911fe1f796a708fd134e33f8495268a28b2091c5ad02464b021cec7750efa0e7210dcf53219a065483941cf8d560422091c21b0b5a10ec09181cf00aa5b0c0438505284a00cc17282e10836134a12dd68f04b5134e96483a92c120d46336837c839f048c559821b0a1616b40e787030876188c23092c9271a1f241d494fb08f60fdc3b6959f0b7e0d420e7c21b0246123c2d6843b08c24b249c683a908f60fdc28f959f045e192455a41239566086c2d686230246134c02a843b29ae142c28684610f920ea423d96bd131619647d7857d0bde073c378861a839f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aec5704ae991be2b9e22c8ae1a4e62b3a56fc14d1d65256e06d87110e16204c375865312b616c439d95810ed12b663e78dd48b7f1e0c2df4ab98f9e376a4b4c0db0e162b64409846d036e1cec3a1865312d21082519c3b102cd25a615d8eaf146516fe31185bf2b72080a2dfcab90c4a49cc00d8ab912d22b7c2d2861d088607cc51b8a3102e61c5c99384590eda237c41788bf0aee122428a952701da03cc2df4adf83e61f3c3128dda92d3006c55c81f315c24e8c31281f30c3a28ac4048adf146d1a8648c87110d421b6410992a90cea25a415d4ae1987e357430f93a31b1a2b7ea6e847c957f116456f4ab98c4656e40ff4aa782ea05cc6154a938d4a1cd2545c2d30dd6194c0c89581069d2a063e78bd694ef0abc18c82cc94eb07cc0054317916606bc18b4a718a76005c0089679068129ae0ba876f29611f8e21f861129161ef437186d70eaa1f8c0f044478ea258f205cc465088e06dc15880b8872f0f2c1cb4a3d86462dc2398c175186d0a8e23382a32a321c5c39887790ee6174439046bf85a61afc37187be85c70b8c62d409b8fbe026c15d8a339d7a1972064c007000a03241a048a182ea22824f6c43b0ca20fa489749e9887619441f493e8935301c4ae4499d82ea05cc573493990421f3c49c48b588aa22d24adc65305a6204c06d8691041d24fe32982d3041e1c4496049399b0a0adc5fc4651844a110474582b308ce0ce40db9441045e08b41a786511d52267432e48cd87be2caa171c52b146509c63a7963c846b1a443ef410186720fac11283752bd6396205cc0b925521b9c13b82712a8d02e61588465088e06d492a82e3017208d4210830f020226a245ac3cf12b5178e0ba85e2914749e452489dd04aa24ba44cc5a52b411c563ea8dca8bef109c2148b9e8bc701c41e781aa8bbf1f545ea45d78faa33922dbc61129b207622d6c5f50b721c522d1c3c5127115e61e9842d066e0544a5a451f87de56b228cc0a914e913d660986d118d113ce30c94751722163a240c7d518850d761f38b8c84a7187c4f4401ba4e6006a11ed23b1f1e1b3437880251d623b4c10680f12cf9049622a823d1195048e12992d30bde163c24384a10a2d006e2bc801b08c24b243e492c10eee048c68c87cf1a7a34fc385865712ce0e9c6878d37097e2eba091c579003617d4240892912ce186455c8123001a16e41ae8125176613d46a141258a3a2c9a091c01b0af22ae424089290c324b2431184f3024616e409281ed183d04962fa861f024a18a2091cab90902006c2bc8519024634ca279c3930bc512062bc801b2b722b3a092c8cf11a248ac41092c713d9006e2bc801b0be217d42fb89292b72381a00dc5790b46003423092c90f921ddc00d8125025224a44b3861909020abc18e95b91b4a2f9ca5b88a510461b3443183a92d4219643a489771ae512069648cd7173e33cc25f8a7119f104a6adc8ad6824b11843e4877725824b2459e87cf16ba2d7c385865712ce0e9c5978b59097e2b7200dc5790b46003496492c10036147c4b389290c32035c44c95b909e60c7405582af154e11842dc83a9170e2fb41b2845507a60494b5086590e922ef404785de824b147436693950b6e16b45ef81250252125c06e806b09021972279ce3f1042234441288a3015614742dc86290bae13ca2efc42d066e054471685de913324a430c8967001a16e4adc871599fe2e9c365c51d015213d60a78a75148a175c2ea88251046228c45984f48a3f15e42d1801b2592003428f81272b721f8446686cb03d2003437e80ab0a3a035ca148ff68d970c7405582af0a3a38fc21988a5104a1b4440688510e2a04a416583a9197201ac49f82150d5a0a9228fd5b91581006e96084610f921ddc964800d0d9624a44b386190b722264adc8ae31c7e006c59f8b631046147c1e984bf029e20641d48497035a2cd432c806b272a134200dc0af1c7e2d8c41288230036053c45188b30bae175427ac4f514ee150a44cd2c9001a2c3458a8ad5097e2c6432b8b0a8d9756e444445a38af22afc2d18929259218642b78da517ce115436585790ade29aa365c61f12ce16e4338c17115c237ea2d1c579157e2ba449486190b4619c40f68b868ce3168c2bc8abf15d219c428c81ed0246312a338c671072624a430c896703da0ea462d8c131326503432c801b104a1b3451e4671a592259c0f68c5b184e12fc61a45a38af22afc49486192592259c57484590b4619c428c812317bd19c654086cb06c9168e2bc84590c3e4b245748abf0c4619c428c8899072622d42d1812319dd22d60918d9a913324a496489670bc6226471f881f2456076c06e92c71526366a44cccd319fe12fc66d4671a58211843e4867108b24b2445a439388c21f243bb87711252179c44c892f056a0e4a45ac61f0b7218a45bf88d102e220844e0871d113119c6964845915f5178e23087c90eee1dc449485e325824b244b3843f125e11ecb5083f70ed219c433482e502622a2cb4896a911692bee30f85b916fe26fc0b88d5695eb0534b594ae9957e15e42b7d2c10ade02f253bc6cd14ed2b861e98adf829e21c256bc7cf1c0d2b2671f80af27c12afe2bc8ab9157e2b1e0f687e095831f3c6844abf8af22ae423087c90eda4b2455dcabb0872187c3e78db7258e05c41e9882f08f621bc1f78397047a32e255dc61f0f9e) (q (ReplayFast.packedGroup 6 0x15860a98560936b48ac85f4969a8ea4ff472345618e9e15824aac31f07c611d22dbc52f0b6d0b3e47982ce85670acca36493989c2488a383ce0d259e360232cd273071e34143838d4b06363a0471c86cd07b219646c048d5869e445a2cfc52b0b3e261a135c52b04d5234e2de943e91a31a2433948cf888a1e52465c9750a25228e4ed89548793114418f83c88697119c0c887cb06961dcc3bc870b039e1cda1e4c3c908e922661a78190901b1d5c10943d5ac220f54927435f815e56f471f434588a20f0419b911302f90936b648e490cda10fc30581f908ba0ac450981fd2bda00fc0fb835f125e192c52488a3049a0d14004961b14dd1fae3de87bf0cda1bec36095f48fbf1704a7d477b88921f04ac1914e86c30d848a746cb820e293a35fc59d2a850d46532841b06a11a860b68ad704e3117c31282708a3351d437194ff0c320b4c22581b508ce146435f86a084e305b4adc827088bf05b409487150f06117a328c3cb063e5024556462982c600f222fc12920c909c63ea8a3a825305b4adc8be708be169400d816d025218a4adc865104e224a42f8881325821a444b381b7087e11843118da50b8a3b0ca76877f02ea1cec3a1838b2d4210846b986fb0f9a0ac416e954d2ada18bc653445f803605b4adc8dfe84e324a42f8896708be37fc6b98e5d104622cc1388dfa8d9305cc2df4671902625a43bf46519d2618a600d812903da05b4adc8be71bfe194493985a518aa05cc2fc838b1ae64b3c30e8aff18aa18a422b86708ca3006c0b695b91bfe04a40f68c550b4a2f9c2fc8651003e35ca328c17315fe16fa314cc2f1a322afc6cf412982da04a22f1c3c50b7f2b7c72e438b871639722d6c5cf0fd5166e0ba8173185d1466169858f076718ec1d944e98ee60d3c109865888bf111474592c107d2204c3648779069e083c32c866f24a50fce1f98bb902a22f8a1f9c14d029e35ba1d9c711123109ce139881e871705341ef8eb285af0f5c212847484bf48b40bec42708a20e2a0b6c7d504ce05b408882d682db0ecc16b817d04ce16fc2fa801b17aa3764672861d0b4a02bc71f8433103e209441088bb10a22344314851d169203dc06d881324e60dbc32e876d04be349c0b7946f1ba605b436693950df652a4761866f263232621d9c2d702fa099c2df801b17aa376430e85a5138e18446e983b31692147428c43b39bb2271c3088dd30a56036c409869108da2f5422481b7130e3584acf87df0c86106c07b838f0f76197416e818f062f4b341be42e385c629142748ea285af05f42df8a2282fb099c0f4817c84e722eca37417d8036099c13981ed0b7e05f406b89670c4616e42e282d715c6147494c8ff485af188c2e285b905ae187418b851d0b5a10cc46543178c3a17d45b18b19136a02bc40f88231c7a0c5a16bc5f503ba1b2c705417d83da0e8c2d2861d10261db44b380db087e117c2fa862302fa2b8c5f6851d0c52233c46888bb1162166c138816f02ea2ef432e83650f9a123c4de417d83da0e8c2d2861d12ce10fc22f85f50c460b5c28e862901521b2c4df88d111aa234c6bc8821101a20643e6817d2b3629cc4d442d792ce188c2e281ed0746036c4098691087e117c0db8b630a56261c59a959f0f9a43443ef956d160a0fcc94896a105ae18ba171c81f062e208a139c26703d2099c2df801b04e60b8c30e85a50bea2b0457d8e3f10422344314851d03da2222171c1ed039109ce13385bf03da0b8c311801b04ce07b43bd85a50c3a17d431488d31032234441086230036099c0f6877b0b4a10ec06d88130d22117c0db85bf127222243e687df1546106c15885e30a0a4a441c789ed0ca20fa41d99665143e09ca133c5bf04ce22642f98c430b7e099c44c85f328ea391c3368619036a006c53a86fb0d861b046ec85a502e61f2c3e285ef089a1db4294891294eb099c44c85f30c46080c2df8267113217cc00d8dd902e61694a3a8e470cda188c0618e99255e0e3c0c68d91071a0f4c87049c188b2264e9398d28913316fc1338a230fc2226428e81f31111226600d8ae714e90b8e28e888884cf16fc3118abb03fe006c44c82670bea2e1c63089930b4a208c459896705c5099e00d889904ce05cc2d2861f16462c5c967801f15d220b441089c11c7e23c467f4b1796562bfe1df8ab6919717d431488d110422bfca168e3f259e33fa133c01b1132187c21f8bf11a0616e471f80af0866207c412922b10a621449638daf24e64b04a6b89671a8e1c0c6598e0b08b20abc46583e70632299c13382ca9133226463085a50c462adc21f8461170e49cc49489670bce171462d852b130e309cacf83e907de0c14ab695230c5e301a44cc623156e2c5c0b985a50c3e0efc21f846116462cac967959f07d20fbc2e2956d031a2ba473d9105105e0c1440c90af219e226413d814f19592c8e230927312ce1f245d98b2317d92cae595881f104648ac40c88df113211640a68b31a4e6344a595c1730b4a11842fa8e5d24e6259c3e48d131af22c8e3b684592a851e463c88914962f2adc2dc8bf10c3e0efc311927312ce351c2e28e0b08b2053c43881711b5e0fa4047908c957716fc55d906495ff17d431488d1104226fc71f8cd295f71f3c5fc4ae782e616942fa8ae716fd2ba696388df08b253ba55dc01b0e8e11843f08ae9105a24e400f85050ede) (ReplayFast.packedGroup 6 0x18443bd417b92a205220a9c0c70dea18549e641498292054c22294db02f514fe0a785ff2ac505ee0bd814902a613a432b828d259e33646808a4f182105ee0a981490cae05240a9817b003e07b46d692cf03e62adca4f83bf07de14fc50f8a7310221154219881f18ee48ac70488df18b10a36274854482f7054c0bd8149051a151622280db0cae1c44338417b82f60a346c78c4102a6052432b92cf1bae374453280dd0e2e28ea0bdc15302920a34aad817b0a8a49cc29f45459dc2109c176831b02fa22ac4408e3924562e1432b8a168a7f307468d8657259e35144788d4088171c6c43d42cd8fb223ac3a9428d829213a40a9428b8dd20b4ca6d85b1081a1c443e3868b0e5908e62198ac882a705241668239051a054c166823919b207b4608817119a20f1467e85b502f61e6c5d2415382a60524166823905160a36308948b0dae10fc3de81e1156e1c4454983f6851707cc04781ed2cb25a5c55b949f077e15bc50f8c5f031a10cc539828d0fce0cdc1459615055e115472d840a82a7052416682391aaa5a5c6d1843f03e62f140a68e3f1046218c0a9861129161ef436b874903c2521464883198d4a25120a9cbc51c7e208c4598a751aaa10b46d481530b6a15141fb8a671b3201ac357969109ad0b360a4817b0f0607fa146cd771af6597c4b9428b976212fc6a04153ac2a023c2168bc51b521d3c2da96112426054c533908110462aec03585cb10c61abc739835884730524a4f8149047210fc0f6969729ae59440f9828b19a2330c6088cf7174a180c4d192c91a010a2e21f94d703e65a5c1458c851a222eec6b882af063210cc71f8ac910461b3445996a129161d2430895cb1aed0a2e21f845b08f60efc0f99697085a235410b828d0c22522c3de86cd0e920a2c0a6835910ca219c42887e71c7e29dc69d428b8c22522c36b853f0d9a2ec41578319059a213c3f1894510922f7434e828a851b023c14683191762054c6a048d5887e116c23d83bf29ae07cc0f68c79180a2e4c22c814d260e4b2465842398292527c11c428dac2a29e211cc28d04722f4c6718d5f1252325c0a481531ba20ece16983b311a908e61468ce31252349411c8d5f192e0c641fd96aa87ab1714840428d95be2b5c49483fb25e6052416983b311aa0f54409877304260d3c964828c87ab33446618c71174a33f422883d4851b17141468c852cbe0c948ca428d8b8a1cdc04786a9259637a4b66828d21012b7e0ff8ad78a32052255fc0b709fd16b60a681a90b5a16fa494c14905a614641d981ff10261dcc1a782131ad105ee3128149829232d4682817b1bba07cc5fa843312524b3c70681ed07ce319463b817102e657a2494c17b07ba37720a4c17b1bba07cc5fa843f29ae2adc6d983ef1b0212fc0a4892889f7136c27d4abb990a0cdc6484811978a32446d4843307ce31da2d6c5ad1029054e3a781532c224984a42447da58e11f4b59882d0f0a204253ac3df1aa929ce4bc8e3f1bf129be0b883d318ed280e2d582ea936b00440028ea490af18644b4481190c225da392c17304bf16ac2df417b82f6097c5398e028e0f06bc2278427066e0534409876d29622694436886f0ba6208443088112c960702160c44f084e11d416088828a8f1c942a386dd0dde1d54325891882f705ec6d98d051a9629d4228842704be380c1e6885718ca079c5fa817d1106208416089790e0d215e1578451084e0f340be8881245626d474480dd1406384a0bdc85718ca097c701861502f5215e6828d4b08a20f94537817c858306bc160417b88ca03dc0f2818102f6215a160c14d066e0b02455ced517ca368c1e5847511062084a7192cf1bf11d6e22288ab0f7e4b9495347259d1a151c2d8875b0e4a24621a4c8212d1607042e983489547185426d8a03138a27ce07988568583218441081c503820d4c1ab85d305920b044f94a038c2a136c3b589c50946215e05b927e883b215c98e436f94061854942836f0e4622ac48481e1083a2aaa539c0f9251d285e9ec8bc493df1b74377834e92d31ef43df866d071d21fe1f28a168e33031493f430788420c1c1de46598dde1c621d6c5a12d690e0e44085d907590b5e1eb924b05ad097e1c18db3089e3414213825f18ca11bcaad81e717ea38fc71c881f14ea21ac6a5881301ea1db432e816f296236049678c771c190e0e12f92c91a0a3194709842707ca079c2d58bf50c0638fc410888302fa352c07a865d02de16fcb5a870684bf11bc32c955b04be360422284e71b6605c4682842724e64b3c6a58e0d14ea0e0c2da96b501ba2fd430c87ea8cb3074c2338659071e1f2431d863d074e2fd212fc46f03a65b1c539834709ce097c2358bf5036a112ca3a8e4712d22e443368755292a27bc7db434591561f2212fc3d7068e34146a5825f03620d94b1983448473112c30c887f047129ce2298a730c065a6caf34a7586363412539ca7328ea2fd2539c38f17ea19b47234a6f910248ac46f95e694cb56bc95d8ece949f23c467e43d5863e0f5251dd327215a4f7c28a8697057d17ee38b85fb2b6e1b8c3dd4a1f970a2f145f588f117dd235616985b103c21b8c46a821290f33b0c387465790f2195a274c2d303221de427448c381e600821a2cd4b1a0a36041a28db287ab10a41ea43d18ede0f440bc95af118616a24ded4370b5115862b092612839))) (q (ReplayFast.packedGroup 6 0x12f625e8270824f288c093961304cd049e04d812720ca1a84311817b0405049e04d862303fe1114006809b036a18642408e4728ea1d743ab812708ce09d48a386c51d3224641b6875a824f158c9678e47111a11140c6812704cf05b438a412785de03141b985630c4617142dc8173024e3ecc85782c30bad049e31185b90b8a433a006c1272b72026c093800d09ce11bc133400d824e00343a385691bfd00360938557001a56e423484590872006c0f984610ad24b244ef8ac30b5e1f3c57d8db7029e187c0b8927510e1003609384692b7200322b2c31d2639003600d8569001a116430f888915824b049ff80e3055e0c74a3e4557824e026cadc87e10a9f15a400d4127824e05b42a781270faa371a2a7c1270035076e38b9327132e1ccc3b88276824f1f540ed81270f9e544c6ed41db8a9e049c23485570aca1f54a8984590c3e27c45408345193a4c9c4cb80dd0ee208440ed882d10425804b45456588820e8ca1980c7144a10222abc617036a327438b9327222a4f022a7c127013612f6a8984858faa28da100c623090a07fa093c4690136249c093801b0c462a8c49541278c46080424087d50c4624aca3a8619001a175c5a481270e2a1b744cb858e88d312f423495b91a2512f623487d51a151216893820288d3026c24295b908de11a41338d3c876f0edc8ad4485890a1f54693448584e2544c23fc7d5146111a62b48ace871b573c150409b871a026c3ea845f0f0635842b483d58f9e36121c6c7d5013607a40888a2a84631214118916485ff57c41c7409b8136079c0f6862308be1e0c17f892a84e709cca16409b871a07a404d878308be15a4444409b871a07a404d8783036e117c3e784bd07aa27b44f4814508d21d242fc8569074611fc9228ac288ff0e8c2d2862311722074ae8847f15690f5625e878303d2117c2b483a30b4a18740068439036e188c06d88130f9a1c8c55a877f15562b0c295814f2ba236dc40a88bb07a915261f78378897b1e0c0f4845f0ad22bea234c54f04450f560ba876f0ae50e4e11595fe81370e343c181e9087206dc06d88130e3a0e4c1df83e907de026c00d856b0ad222245608ac3156a16bc0388ab315f50e4e945838c81371a4423681b701350e363c18548868b1f3c6734251863a094219ec8130c2a267c14586e90e761da4542873681df03bcafc43178e26136c555821126250c26237892a860b0c6c5d342ff888a314a178c11108bd0bae018931684a30abc4524247836205c430081d505e60bc492c423d818e1bb427f420b8c0a2a720ebc7790ee6084427f418f88ce4e34495417b8c2e1c620a4c453048d03ee7b780f781ee12f48fb40f7896e12e47b840f580ca062a064d0ad110d018e040807b0041004e0a481530292112400980c9036e03dc1588a5901ea11a47698ad1061e48ec05f820d00c603ea07bc0c903da03da069caf901a641540ce8f0a81ef0524064895b01ee4bcc0eb817b07f2004c96781492b3e032450d85c5140646520bdc0130292567c06481b708920ce42329441115d03de009814901924b3cacf822503ce1124128846d138e036c486838f14361ed4484818f067a0c5a064c0130292112406480f705623a8422e823c81ef004c0bd80c90292082c967959f08922adc2308393127e03dcaa6956d060a17141758a030c5e301465588f119610bae2e28c91140618ba105c449044a0fbc23d95dd194a105c3ab924d125e04c4abd945c8193052400980c9056207fc06186191c8e49344f040c983fe03240bd83f92656052430c943503ae05240bd8e47002651d430c8ffd0dbe4b3cacf820b12d6432420b89210319097e2148a6684a3567c11284490f7e1eec2bf88f90bce1d5ca2087cb0f92055e348810881930524009817b03fe08940618e99019251d4723815712d61b7c1c6820f236a01e4128945c841705bc0a4817b05d636b20bdc013003e05ea0ebcddd1a960c7c65a417b87aa07fa07bc5e7068a3a52009c149002603dc0bd84490dd62af43298a0508c224ea0bdc3dd00250596002816481ef05240098a8b07b9004e00994650291004e00980f71a4a37240bd81491b1e2f4c3018d5f17a60534217833708aa0f1422481c5097e207c4118dd110d6218c30889d712ee375c3a4852f0f821b7c37888f303fe075c0b785570b3216fa0bdc14903ce31040618e99028a363c22a8d5f078a11249838dd728ea265c36f86d912a64a1c17540f781ee05ec6c040f787ae004c0a483f5041653fc07b94348417004c1fa83d70292097c1058c65138e03de3088149011e58540ff846d138e204c17f80f70f86243217fc5c514064202105c20b04bf079c632814901863a640a2825f28ea391c36f81e1132e21fc709425fa8ea052400981e701863a644a99287134e18641fa83d708921bc472394c10ed205a472386190292079c0da82eb1b5a171412f92d30f8a43ac87085070ac90bae37888f305d6172ca6785930942273a175c4970b2e17a429a89092b09097e6d685c505d64382009c17b05fe0c246928d5f1b92119c2b78c4103ce004c4868bd31bae05bc301825e8adf357c17f845907aa2f4c0a693072592375a1eac1490892215a184c56f05fe052422495e708ce4b244b48d8118ca16ac3e486110c3258544868309011e0f522b7c1490892579c4b48d8110fe184430c96148a8b) (q (ReplayFast.packedGroup 6 0x1d2c61443d58e9a290a07dc00d202d03de07d80f7240212ec8fa43c3801a49ea1e0cf4f2326046c7e743a3822a409a1b7c00d19c64fec5a3435fa94e05f219eca9f022e047c77f4301801a36fc5a983231a610bc61788caf0e9a320a178c74b0e9e3222177ca3d16510b2e00689aa856f00343e88d4c84e300343e88c6684cf370c2ce8dd484a732e4128c7d1193108fe0068d8f223e31020aec00d02b908660068b6c83d30c8c2288ebf1d21013e006804e83c31cf429d40ef8e921b1206fc72908d64bda062c60f018a12f43889284818b183c25e836e81370ac421d92632d2a2942006c09b001a03142bf80ee801b15fc0f0800d2b72031406f8c26801b49cc0f481e12b72031400684690432584c1d18d730a3a17d42d2882a843307a406284692b7620b441095b903c20864a5e85f3177908660628cd283d356e4062800d16690786adc80c507a905b634783b880370f0400d4139a0923f22070c823103226ea067c0570315031604d80c50c4624ac0678111001a0812067c623018a003410140c5819e031406fc56905e1031693980cf03d2026c57d800d1112036c3818acf018a141406f8ac103c20e8a06fc455066e10bc0d794bd014e0abc18e881f104a507c42988510bba1ea43d5856506020b2c06e80df01c2082411f865d043205bc09c40c5819e07a404d8afb001a222440980db0d224b243b981c90d42031480c898b0d9a094456040c5818a2bea067c0cf0be6003474941298b3e2d8a067c461013600343f0812907461a84067862724e61f24567876d08b2268ca518afb106a2b0a067c00d11120e8c2d286a10c3e26fc57d90b5028a5acc28289cb156a18d456780cf142504a604d87e115822b8400688892b76038c22c883110aa559c2b2409bab721e0c006888c80371094a92400d801a15fc0b6801b01360f5200dc00d0252153c006801b025207b421f94d703e605b413382710f220cf2094c00d08c207cc0b6835f15f6141415b87c9103e1db443589c9158d006e00d800d013707cc22f401b82da026c0068ab504a60d7c23085050f920cdc1e187770ee2006c0f98afb0bf2582c4b2821515821b84652409b868e026c0b683f702524b24659412986be003496481f304e204a415b814d2c26185441182ef29ce218c44e435fa592094a19ec09b1b5d0bbe04d8d0284e3026c5f8426781363182129c7cf0136385a075c12f01d505b6adc800d8faa05b404d800d05de03ba0b6c09b001a3764964825302da120430f85b90bbe2bd4aa0416d8c460034495816d0136376440984fb0dde1b74479425382f605b6133800d8faa026c0b6800d0bf60d7a0b6c09b04a60cc40b6425381362ae4964880904a61dec15b881f245624541384253867a026c55c92c9101206d40f3848504a615ac56c433d813605b2006c33d293e00321afcd5d05df49cc0064217864a29a410b840506bd05b600d816d1b8d026e939809a81df1f546b040c58b3e2b0a04dc0c501de117c077809b05de031457d8acf07aa17e44d18ac688bf15a422f41e18a0a2bec2fc81e081df1f5407741e18b4a075a077c09b0c4a0bbc0628d6117aa349c2d2845f0bf2268c0eb8c431b2206dc30a82ef018a2f5440980db01de1de44f7859f0f72374c0f08abf0a661b1a312c2ef1445186e5238db68c331d54109447fab5a104445b42efab720bba216d0a7214a09bc858440b868a186a07cc71b081603e4b414345829a05445e7433d8faa28aa177c2ef018a419a177c0c504e2188c22f833d03fd09c63c1848483af05d42f140c583e649cc04d81d7018a391c22586190ac6188c08889690902099c0c6899907ea16940b982ef255e43820ebc625018b03140f98a22818b49cc0f98271018a079c23f809b047a1f54242845911be20b40b9856314560d14157842d0f76119c0eb87c88f7728ac24281b1031a20244cc83f5066e39d23dad4950e3e2482375c6eb0a89106e05a88c284630984118436188360d821afc43306bd09ae2fe826a8f3711444aa477b8faa2a02362c5ff2b610cf6a89833c859f18fc16744478bfa111a307c60f0d89155e05f85568ecb03cca4642b3836e279a04dc347013500361a3800c82db139c0b640b5816a0aca3adc42912990afe15f87c48ea720fc8a047478e8e51ec1638fc28e8f455cb7191bc8e3319b43b247158da237822fdd38d081a17ea388c4131556242437784fa860b0c145d946f5a9da1bfa362c1b90a664e9235dd5b918b519c619c8e2a851328d41448c0c8cb3599435b465388664f84b45463d8a6627ea078c0f11529187631d863d0cb1185e790828721c5184663586bb1e05033e15880ce8c030ca463945d7ab2a04222d7c6a70d5a04222bfc34724e6026a2b7c15b0041147e21c851e8aaf0ac4220937c897b183c4f94127958a3ca204dc127003e0034234809b024e155cadc84610d42158c25e845911be20bc45f81730b4a18742b7860f0afe136c96087230e3a1f243b68ec30aee1c3c24489d5112915fe23086a10c46386c26d92c10e461c7443c87c88adf118422c8ac32936528a2abc1270ad217cc22f44bd897a56e43f044bd8ad209c40b68c5484031c5c28a4127824e0034234809b0faa12f41008270897b188c0ff82712a5212f413887cf0c2e544c22c8dd529461db422181b511e21e34404930704ea4ac40a2867503a1) (ReplayFast.packedGroup 6 0x65c78c412791d6049c0d381a51e0923ae79090e10346415a27ac4f518a9230e5d3942917cd03c60dc80f111860e1246ac17302ea30d2461c005061922e674187931cfd0c36119830d083f107c20980250d9a4da244ad5b907b9183e1f283df0f76057445c88bb1186225225ec60f097a3272461c3e507be1eec274818e9177003449548b987ca2142457c7910fa21dda3d5c46d2a311cbe35f87d10db91ace20b938c8c6b1acc970958c8acf143439a4565881e55f22a3c79b031e1afc41d83cd1d1205f43f1872f0f2114763e886348243304c67f88f11a05004e3d58013184e0484077c013184e1eac28e8d850aca35cc0f58bbd01de538c3b18d7881df004c61388130a3a36142b28d732c26334c3d583e503d62ef40f78b350c16208c41088b3110624040be8d571a264b244f785471afa1ee40778d788acb004c61387ab07ca07ac5de81ef166a14746c294cb1042220c23685e119a605f4598451d8f56004c61387d1024307c46b040138242004c28e96f2824314745de80131ac2114c0e987ab024216642b28d7d0c4205cc46f882d105e208440c88bf29c635e42e18d6b07ca1f440d58d850ace355c0c683f50ede437c25785768acf1eac0f18cd31c7e03146b945658f5614745de80131ac210a451085651af104860098d610a3a2ef40908d7929c6207c91596851afa10a42b2d2c91aae05c41e58c7682431eac303862d0f55004e3d5801303f22cd2009c51d177a1eac0c992c11b0a1c0c513860524e6344c071856519a6004c643832100e2159c0908d731157028c94a456581c61164a5b93750ac9004e3d592731a26038c22c851d032636145138461177a10eca6b847b1aae0efc0b88c7703aa35e44178a2f103255fc6b5400d801a004a452c00d2aa122760068dac87bb00341ee4895801a556a446c00d1d7522260068ee0910f0034a61487b801a2c9243cc00d1a9921960068e1890af00347024853801a2fda428c00d168d149e00685268a4b0034292484f801a2f12424c00d1b3120fe0068d8e907700346da4835801a37e2415c00d18b120960068dd0902300347074809801a375a3f3c00d1c251f8e0068e148fc3003462047d9801a31923eac00d15e11f3e0068dc88f9b00346df47c7801a37723e1c00d1ae11eee0068d5e8f5700346c047a9801a360a3c8c00d1a0d1dee0068cf68eef00346714711801a341236ec00d192d1afe0068cb68d4300345d24635801a2f4a313c00d17b918960068be48c470034655461f801a32d230ac00d1605148e00685228bf300346a545f5801a34922f9c00d1c0517c60068bf48bbf003470645dd801a36ca2dcc00d18cd16760068df48ad700345a94569886625ea2a0c51500aa278a28ec00d1b0207dc6b0851d0896266c4f28d131aae1504181c3cb02e2114c19180e3060515060fa8b348a3b00346c081f71ac21f446c244fd8d861a52171c2e3179213f43e88bbe89fb56e41b242e386ca00345e2944f173222141718bbf293e2eac1f2817c85c700340c98bc482ff023c0bf85c684cf1f445fc413d812a04acada403b932600346ef803b027a376c2de8dd50b3215a45eb814f0bfe07bc62292c91b2605c41e985e30b7206a4b5a8d630eda205440b83ff29ee1f244358821082e22d45228c9b0146493209ec00d1bbe04f428e416787be16b209ec00d007618840b98ddf027a20bc45f8267103220b441081f517ae074c2b185990ad6370c9398d2908b2059c2b986bf0b9e375472e8d6305c60e3c199967b19350cce3b0833907d608ac1c9837b08462842171c03b0b3215ac6e18d93031a0f4c0d584af21dd099e2cc857702cf1db43b781911b2504f634c899280770b8c0b3803b1bb615ac6ea826702790b8e006936b1bbd059e006803b1bb6377c0f78173188904f6006853d0ad22f5c6ef803b1bb607bc622814f02ce04f4ae183331cd2136c1718dcc827b003401d8ddf03de14f42b48bd7029e059c6228ddb0a8239ec73e905b05c6373430484db09fa17bc09e80b68a8300340a78c451bbe376c988818b1cce39a40a082e327623732199d5c301e6416c032851082cf43f42ce9098815b1cdc38986b6807700346ef856b1b8607bc0fa8c4517ae17746ea85b3029e059c2a08dcd1fd6423405780ad011e339c01d92cd2cee43c42c8859302e21a5c6c98775153609dc6f0403b868e15ac6e18dd50b66042c019803b1ede450c03a821d1076217419991a48a8300340b392951bbd059e0068ddf03ea17742b58dc303de311409880f702ce1824006862d1bbd059e6ea8bd70146291441188b3103e48ac0a785b30bfe3dbc84685411bc201d49a580370a52175464d8167258e1aac00b8d93152e03622eec00d1442377a2dcc00d029e377c0f78c4508b250ba2d2c3fd04e515ae2b58de085c7053c2ff85a10a5618840d882e28b3b570c988456b801a377c2b585e528e234a43038dd50ad22f5c0f78c4508b2053c2ce8ddb092e26b22cec00d1bbe181c6ea85f10aff18840b985a1294652843c388708ad700346ef81ef188a18b451785c11baa376c47893a31b2515a600681f51bbd159e30180a90241153e33393d28a3b07bc6224505a17643241368f2089f740ccacb4485890a2e2c0558b8e890b029c0548c6e890310342b3446980b6129a22fd111058a0b1c7de43f78a124e0a1eac3d5184a)))) (q (q (ReplayFast.packedGroup 6 0x518a494cbf90fa22f52486d40b2a4523b60b9953d11bd227e1f289908d7b0df419c83f88b6f2abc99c41838b6e1af40c1449b8946126c2e347a582e62f423cad57727011c1e9c193848d43166c0b88c508be7048470545b783063dc425791ea8b0f1f4463443d18bea209440487e107a220fa174c4490dbe0ba2184cbd506122fc228bcbed0e962fe217fc3df260d07660ec8dcb0be607c417f44fd947e51ba17fc5f303b2372c0fb8be72af21db40c98e0718aa0bfc0098e9d103e21ac4e48da5259237fc31081730ab50bfe2f981d91b960bfc0fc812885ff1a8462a84fd01c607646e595790eda4b0438182ff14a6369227ec1d91b9610e4230832108f60fbc65342ff83b2007c6e541d98be60bfc09481d917ce13f46ff85171a7a11441f281eb18aa5a140f4882f07fe109c215886f13ae33e470381e31b49145e0ec8be70be611ac4ff851689fb13f49648da489fb07645f382ff025217cc3e88e070896266c0888d3d060631520ecc7d11c0e161c21481bd05fe11bc2f992c91b4a057c6fd8a6f097e3154383801282bf29b430585bd0a5e07642db85ef03f6057c27e45879bfe1e5462a846d036e17cc2d583e5037a0bfc09487d101b6204c703876d0c16271c4678cf901ae004c0538329029a167c2c38dfb02de07942858fd707623e6a3cac1bd127e0bfe2f9889f0b3223b417f8dfb0b7a37fc1f2879518aa1e948b548ed97ce07d42f9489f8be60bfc9b58dfa85ff1e5462a82ff0be64b240fa8da517ce1f962148a6e85ff37fc08582ff02421e5462a887f0f4b1f444868e068f2b07bc2f9470788da233a350d2731a7916b6214894e8a2f1f44703430982160bfa090c30902160bfc1c1845303a6158c214887f029e16ac1f281732d0a05240a687d1105e004c708881910de1f94467893b0356119c235874900d636ac6a1876f0ca20c6c1cb87a5195a048411d851687070c241c181ef18b62e1c2d585cf29c6053c46a859f1046119c00988b3119e09ac6344383821606f417fc12905fe0c26006830885ff0bfc094838306ca16b40fa8b868b5b447c478801303ea099c9678bec87070bfc09481f5170e21fc2d583e508ce099c46783830847004c0a88bec8707181c233817308a629b43ca85e10f92502c211841107061db40a48913060a0c942948b950bde142c45b42ff825207bc0f3c1e70be1040622081008433003443241d182ea161a094c2ff16e20744579821902222b8c23688cf002616b405781288b5b02bc5b1821905fe2dc430581d115e607740f881eb16922b8ca71882310c611b44e388cf25922c640098579167d145e34e8ed6815f086417f8b712dd6086417f8b710c16074457981b70b7a077428b816f02ea2cfc23281eb03ca2b8c96780130f96271c0a68b190ec62d7406b850b015e0ec47cf45178432074457982ff16e216f40f88b4907ca07742cc8517167e11940f58ae30f92233c3b680130b0f16b42e685be8a2f08640e88af30a2e08640e88af305fe2dc40f88b4907ca182c4e392cf16321c1c009451783d62b8a17fc89f03a21a8457941d185fe2dc444f851703ba05cc31081d1043207dcabc8ae30eda156e2d581668a2f086428b8b4912524b2459f817108ae145c5a482ff16e2074430289a50eda55e228bc58705ff145c0e981fb0896074428b8b4907ae114c212821905fe2d8c0a885b5133627944768b27167e21c400d83370bb2091a17fc44b0ab6077410c8517169207444cd8e4713ca07645938755167e006c17f8e6a8ab7145c5a481d104325a14417886f2466279459f45178326086217fc997125d074617f80130432156c571860d03ee110c5a483e511da1f445b888cf133651d43af875713ca10545938b63167e16d4478851703ba20bc9158819110206a40d5817d028a01ac58c81d105be24bc1ba8f012d720fe2476c21902e22cfc4f285868ab70bfc10c801311da2cfc1e989451692064c96095790ab62dc439d8b27086e192c50e876116c525160de893f83a64ea2476c8ed00250bfe009893f05fe2d2249fc2190026161c49dc60b29a124a60fb8ae291db086423388cf16e20bfc44fc7d116910bfe3508af3043207dc571819316e210e49398b2708b2156c59f92c906720fa40ee862102e65a740a282fe8ab71a8457995790eda118421c81710ab620bc4378aad23162c12350c1f10431145e2ad8b491d12077422b821902e2075406e85170b0f1f445b845178c1a391c4cb8643057e1f142c385168ab73a240ee8219032607dc5b88ae3086e05c41e98c7716c60ea451786070a5e16f43b08b550ab616ec0a295f28bf708342e845db801a07b449545cf8852564a070c14d01c25642278c38316e611b49c68ba6870713c45d3401b82e2006c1c188ec89e313c44948b9b0b9e1f445d445cfadd61a82278c6a103a624a40fd8b9b0b3217ec5d08a210b862e8c5ce862102e65a141f2882d105e227c40c88bf03564e8c25e93270e2e2e645cf876d0e66270c2bb86cd0bb6173c25784f08bf724a45cd84530bf62e8ca6e94a28bf724a45cd87d10bf62ea2338c3eb0ce124a60e986a1125207e456a4929821656e40fd49279f4a3f940d28ffa923318ec77e49158c124052486c14d259e004a20ec45901c6107474848eba1fe47640cb909a834f069c82e90e503423cb20d3c1a7210606547b341a78336) (q (ReplayFast.packedGroup 6 0xd2c51081ef03ea0a342148475110248ac1608df111be312a160c56b03ea0a3496783e524e6513c14583b306a21e4416083dd1a190ede1a5856b076e07bc0fa923d14420f943e88c4d029237ca1dbc3b70fa237b21dbc3e50ad607d41468a91071311441c4434b876e0d2c3d4c7d11bed0d2e939834b0f371f4469a4389a4e615ac22981ef182d0d2e18d831f0fa233c4651953108820d2c1a88389264d110636d870b0e650e263b686ab0d4a0f342b5810911e60e2439d8df303de3134744965b105e35b440c8441044a54fc4e945e38d9a4eba1dbc56b0bc61e6c1db83508f4f0ecc96485c68f3715ac0f792730f22109c18d8c1703ea0a345378d2d259e2884686911f1a5d1e462b5944f03de302c0fa828d085229bc67592cf1442332c88f8cec8bc749cc2b58d3306365bac67781ef03ea16640f1961318960a341a881d902e2180c2e785e31bd64b3c6b5440582e2542a11cce39080a08e22cec1eb189515ae2b587d1035115ae3c8856b009e1e6c28c859c8f3757643c8c00d0b3b1f442ce478b83f22cb21cacdc303f22d5a0eac0e308b23a440ea81c902e20e5238dca6d0aa2391c0fd4711a8aa595415946279aca58446f1461f83ee25222fccb01020e1c6cb3f85148be305d41e583ac8bbf5bc4b6444fb9b7213ec61c45dd9e1e422c25d908e8bb325947d145b982e605c464745478a8e422a2d4c28d16822c445a68e81163d151e84784ad211107cea3a96a1191a07ca1b7c7d1009e37dc2a3828d13fe11ac233836f1a65151e9398301a9962084441842908a611bc085854706a20f3423a8e290fa20c0433b83230af332fca278d348a8f11bc08585470af24e8c33b4579a9962084441842908a611d43e883d91a6a34cc2748d0c8a8f532c41088830852114c203c32312650f7666589951ac90f3ea278cbe872f0c8ca7c428d872e2f84313819317960f945ef949f289e2eb4278817d0636220c43083cf06a20a345ed8657176e15e400d8bd916fa07bc0af428d879e0d44313839717c2064c5e58bdf289e13c41f2949f175a05f4440886b24561dbc74488a116fa0a345db43cf8c4e0e5c5f08bdf076f4b241d985c72dd505560aa938c872f1f445e58461271a2f7a1cad2c906a10e46964836f86060d461c88d8706de366c1a883311b290d464248d9b293e345c1c88d87289e335418d835103de30b422981f517824b7c71c435186a2361c1c8d5b91b350d461a8836f8fa236721a8c8490c162cec2378d9b286a3354213832906a22f0408892df1dbe30b40a48d9686a321243058d9b286a3354a4f8d17055e2cec194923706a2365471c8239294a52721a8cb3b1092182c6cd943519aa029c194949f246e544c2d68d5281bf0ac406f43498672116c1db42fba88a1202156d2c903b9091e0b78185075a072210cc97b0025081621584350eed07ce0068204835306a40f9800d080d03ee07d836e835306a42dc820b8f0604920f9c1a9024a07cc3c185b883e706a4092800d112a057414687d483db58944bb41e7ab7204920d4c1252b7204949e881e724e6003401d883b079621e40f9888102fa06a43c8842910a6030c753881111e2076c3f141a9801a00ec41d83cb10f207cc440817d02e207b419a879b0a8e1afc457882f044a110443794dd11de20541e5800d072e08ec4d8859d0b7606a40d5814500d60df4152874928b507ce0b8844f001a48ac435968503aa1f8c06e93270e2e1db4a498515072e16742c6858105fa16ec88441ed801a21e441d803b03da05c41e5844f048e0bec4408a4083db003443c883b02e200ec1e5844f0bb24b1c417922b103221bc4408391072a05f411d88870eda1e2c45782250f8a1f240d588f900d6292a0f3d3d1001a00ec41d81250f52447c3f1949f10f2006c18d81db115d04960f38125068e0f720d8c457036221dc156924683cf0d243e381ed03ce1f620f6c125084a1c942ee844f078a0cdc00d8323048e04a43d3821883cf1f1c0f383231175079e3e383c30e4a177422781250432082c0f3412580261c942ee892b2db6187c1e792730c3e057409481ed0fb2219439285dd0bf204943f38699105e21bc3b78aac824b17e439285dd02ba04a40f687d908ae08640f985f1086e21940068c7708c24b0409285df0f921c443b687710b5221b443988211066564429681d5028a028c06e8909123e08bc1a8412588c24b043e487030eda26f409248658e4a17740b888649257004c0ae88bb917604a21a4d2730bf106be0d7842506911c960278129001a1c92432c1ed0fb10d2605383488e4b24ac00f801310ca1c944c585f08e4b0f7c1a38605009e4b2409481ed0e49262e0f983c292ff0a7c35c46a185565184150459b8d42166c6d0497b8e9a1d3c70847258fb2004c39287e692e7182c006445f88be4c3a4b4c1510b4226ea05cc0b9040925964b281a303323b9a4b2cf95033a3b92269d17923ce134c7b6440b9fae3e6c0cc8fac868b102c1a28bb48847004c0a6842292b70fbc1ba49558c0e4a8a4a7cd9b17be37046f5844f1521073e35281ce827f16f450c813f287d0e7e2e5839f23c50ae62f484e111e60ae2446c82310c61d344bb488b91161cda43dc10b11ae0432372c6e5140e0842428c0a9015613c230ac88d10a221ec18f8614929b1bbc4bf49458f06013a1a8c44105ca0d44170493f87d6) (ReplayFast.packedGroup 6 0x57404dc13f0136051c2748124829715dc2ea8574827f04fc0a3c1e7059504fe3d681a88137225410187830785006e00d809b0f9a051c6de8a210136006c6dd814b168206bc14681c11b8610dc3e6815506a229bc09f41558136006c0aa414b8036026c0a58dc0828f006c04d814702ab119c9c68dc08297042c0aa414786a2026c00d876f25be16ac0f4801b013606bc14681c11b8618140ba95f3028e052c0eb84e7086e29340e986211d1213ec416882f1682208440c886f117e38fc0e381ab0aee3374052804728ca1f6c68f87ef155a01da0ebc09b003636e40eb809b003649cc68f881f24561a640f4cc390f0637020ebc01b01361f340d7828d0382370c30284371156071a0e0c1af051a006c04d81e91b72180c3e68215259e35640e085990b7a36f40eb83510766370210ac01b013636ec13582151ab109ae00d809b0f9a233c233846d06a230e44788dbd0cae370210ac01b013606bc14684bf0b3e0d449648dbc83d3006c04d87cd14da182c0d7828d274a406c26d85290b3207546dd89871ab224ec467861d0c86105c3e293c1267619520eac4db203603143b1871a8383006c04d96eb0f9906c6935808e827f07bc61c409b83ce07c40f38193013502be0a682fe813707a40ea80af03ce06bc146826b085e3a7472e9611029a0f7c2e986031bda07046f380a3071215a4678843b072234d422e82b124c62394170821505ba0cd41a9885f10ce06c440d83510516026c94b813e872302bc0d7828d04d63a7472e86031bce58446f683df029a07540f38459260e39bc6f94389815e06bc146826b1d3a079c00d839484d707a40f3878b03d206bc14680af1ada14b40538ccb2b2e359405181e726421bb46b541e98582079c0c9826b03aa06bc14680af03d214b405181e71c5e2d3cacb92951bc507a605781e7035e0a345ab8ded285a053c4bc8a4507fa566c67880a31bce55e4960876d0d22528c6f9877103d109ae00f81af051a02bc1c481452b220d440f392cf03f209ac5ab882f2b3620646f38e6f13a637ca1c4c1e7071248bc3b083a8871355e430393470eb24e7a0f4c6e1264102be0f3819306de02bc0ead5b9189502be40f922b03d2079cadc92731a6607e40ea80ae84d7079c62692731a6a07e40ea8b5683d3079c0fc81e9169e0dbc624881f245607549398d2c83d306bc14683890c0a10dc0f381f906de07a441188b3103e48ac0a785b50e9609ac2a181c90baa4b241a883d3258e299c6118aeb00e25b6c5ff438983ce07e41b781e91046206440f922b035e0a346b68c4d1bda2d5c0a785b52ba2328c28f81d51a690dbe0f881e686030894aee41e983d2079c41188190602064c145430183d256e40f381af051a18146f883df0b561b240f88c4a8517079c0d7828d1be616ac49a817305150b060fc81e683d34b240f4428b83e231320f4c1e906a20cdc0d7828d085e0d1c411886303ce0f1c25f828b0c3e177c6f6428b83d20d440f3882310c620640d7828d0c0e05344bb89d30e925b245508df283d306bc146888d06a1041626d8729256e4f04289810515b506be0f4801b1b8206bc0aac01b02a906be0fa81ae83d307dc0d7c125003656e43e640efa8ea391c33689ff08ce182c37d8b9126b60afc3e2857d29d9006e939801b01de06bc69994bb0f3506be3e8856b058203bc0d78b551bee27fc233846d06a20c0c62541af88de15ac16080ef003652ec5ab81eb07ca31341c881e90c7103be0778783058215ac077894b003503be3d4828d00360b04939856b08de584c180863906de1144145867716aa33bc0d7882d11063a447148c4b07b211b446780ee8517006c2b5901b0516171a1b7c01b24e634cca89828b1a1a167c69643018036584c14682c124e64b241a88301163e34cc65f95130516029c68685611a590c0600d961305820e5c9648351079a49cc91b828d08520b0423a888310420c045aa81af8036584c6778821035e37bc07792cf1bd50c0614684290036544c374828b1292544427f401b86de0c04146856b0b3a15ac180828d06de006c1f281eb188e0e243e88c4c871349cc60b83230ad6513ca3a8c0b0d9a109c15780ab26ae05f21b7c01b08de15ac1608301051a0f94939845306de0e2431c87d12d0a48ac4408e290af207a6b42883110aa114c19180e3060607a41a884012a66502a1b7c01b06de07621c4d2731dbe0e443cd401b88de15ac1608301051a0f949398b1f03d62bac1c483b7165a109400d814906a24b2431c43b7858211bc2b58301051a04a40f58aeb0fa22d5c9678edf0a322d3c31c88f106a10e2693982c1163e15ac094831b1622513c1db430185820c041c483b78fa22d5a1c4d27305820c0458f84510ad604a45a681bd08de182ca278b110b520c6c71c86cd07b21efc2228b2c86030e241a883b7079e0e241a8842924e6532c1808821110617c41ee8451080d0f7693987a71a650f3e93983cf06020f742f8c7d11bee1e0c62643ddadd615aa1e7c38906a20ede9d181d887130e241e692730ad634cc69594cb10421f444418d3512020f3a1c4c429089e0f34191847511062084a6581d906061e0c623434b885217c2160c2c1076e0d2c2b5846f07125bac0fa85c7051a4b24214835125be11d4441882107ba195c3c889491c7e070431380a328ad0f76237894e858315ac1db83e50712))) (q (ReplayFast.packedGroup 6 0x1ee21c4c6392916072202ec05d295d0dfe158843b08ba1082039c07300350d0676c83f4833b07bc2ed4127824e067219ec33d153e0e8c7a74321822e3bea0e0c3c103825982093c397024d0b86b318a7e85bf18ac1fb42bf8ace0552121c3f7094d083e344860b150a170c358872b0f7216c42a586c6813f182c5428321013e131434685c71dbe1ac20b5cf0b1e26045c77c40d587ca233204fc3211c8e51d40fa860b150a027c2e084cb01aa0afc353816b0df64ff432686c314e217ba0b5c44b133607d4094860b28ea1b7c1d3858f03d607dc0fa820f0c16391ca3a892f25a61b7c1d3858f03d6112c0fb81f502d6072c12181e307ea26640c69699067a0e8a121c50b0f89083e72394750896083c16f816bad3e05ac086420f841e534c12182e11ec21e347c242e1823a0e4419e95891dd5090e1c88f4e841f0a844f283f483070cac17040d5a8ea1b5c351872b074e1f1204fc3210b8e027c76f86b8813f51d406a81f50a82027a06ac72b11a1027e0fa81f7089607ac190801b013e060c2e3860b2442255c28785150bd2138c2cb805d013a263c4cc95d5250e4cbc1a0896d01a9027e13083211c8e171c2b1801b28ea112c0fb81f50c160dfc14a8389272a0ebc36b86a5041e073c1d383f50a6a1cfc96983810b2e0e84210809f05760bb412183c3095e45dc8d083c723dd0f0e1e191a2878f0f1c51643c389a647ea121c3c31e8e3df43408243078f210c473863287873d147ba86810486014c44943af972219ca1c4d44f0ce61a2478043219c8e51d42a8875512621a2c34487c485d3006c1ae83fb011a060a170c3211a4d01fe03f807900410b660048011011508b62d583e5035506760938a55033206747864227833a43ba05fca5d017e06640d18f2682c71a6c347815482873da48738195210903de0f7800c817f426482c819d1e2502d607b84d70035018e006844900c602fc05a8227078502d60a18163001a07e41ae8063000a112405a865b02c60efc00680bf03f2513c11682e10aca06bc3ca93e68287018c05f82d90266058c1df800d000a08cc0fc897302aa0d7411681430aca0ba424c89cc85b3058c1df8063001a07e4050835c82c71124031800d017e058c01a83c282c711244b987bd001a18b403180bf000a08cc004813302c6078416c83518306006a0f0d34f07ee152c0f042d982c6018c4b984490f7e1bc4006862d0b321ef40f781f903ea513c51785c1155e0afc18483c721920ebc30b8c98857f4b8480f87c482c700340fc81e307f1050e00d8005001200f40aa80f702c64d3c1fb9384816b02fc2ab925505620d544dc4063801a25cc3168143057e04cc16c80b500c600340f781f512e611242e084c70b861efc3de93f10dbe0f34497858f0e7e023c1a842d982860afc099800d289e25cc22482d90ba21ef41c486d319420cfa16cc00d12e618b44b984490f7e1b7c16c86d9079b1c8c0a182bf026614549ea87c485ff076418480130c060e2a16cc973089200340a182bf0f7e1bc400d81332d2a02d40fa944f0b8e52cc17f808f05b2023c1e642ff92e6171c22482ff0f7d0b6602d850705b200821e6c4230a8d0afe097841b02865a544b98449057e05549a785370a7214cc1e68499125e1efa1e6c01b0b8e03da15fc2bf0d160f343e242bf828617441e6841b12e6112433c8539057d0f36097841b02865a544b984490a1a142c0aa85ef0ba21a2429c8678878f0034a2783c702e205cc0f18dae878f0034a278c6103c623521e1c2e1082e17821dbcc4302e637621d7c4712d6a17ca178c3e705e10e5e0cb819f03363c521cac5f31ba50e461ef8012865b310c6ec83fd260d0bc61f28c98841b13bc8e1414392e611240a187be82a71a244d94143865a028c0a1820d02620034a2780b50de2106c4b9862d08921ef417881530ebe1d5c24d89090a290bc617884a3071205520a9c00d289e004c22489730c5a054c0ec86df0d9a07e40fa8309029a0e4424d851109b2070a1c8ca2f0db2006c25296ec82870cb40a143538a66157a16cc6370a2a4ccc1a141438d9a009416c82df0de21b7c00681f5289e25cc22487bd03de04c409683530036050c510838902aa1774250858f08450e2652d86d282870044006944f028623d4369833f8d1214520a1c01b002200340fc81f5289e05542ee93ef11ee42b41528143067e0cec1f8838882870a9400681f5289e11240a195ed031a0e848978389a2ca004c0a68b9486a700344b9862d0b3207bc22487bd02a6513c0ec86cd004a1b7c0fc81f50fbe0c24301835302aa1264497858f0e7a1cfc009814302de06342df83af054a0d721a9c6f10dbe0034a2784c50c6a4fc42d7873f06a3050c0f1818c865b1b7c00681f512e611241968131025a0d44517808f0b1e1264ac6868902a90d4631687bd0aaa171a196c00d03ea2884047897305ff1bc436f84490f7a190c50041c38c06127c0e142f180c61f7a16ec00d027d0b2e4b9860b027d06c6a3a81b0858f184c327428d892e1332145c5ab126909ae0a6814f199d085638087f905e2421a0f4d6470421075e7af90dd032a41f20e6c32d039a3f041628ff2839b0b0c1639152838f39740a6952c8383047c08c8fe0835f0f9c44f4183a3863d7425791c082bb073482f407580ea006a0a3c4d5028d055626881830035051eb35801a827f) (q (ReplayFast.packedGroup 6 0x59a412242478c1206444f7901481fb18240db84db0bde036c409857d0a1a1a443a081ef0c1207ac07e810324fe091c2e1947f202a002437080d0848f11b49bc8a0f0fa605520c2c57d1d85060e28693ab0cb906069f78154822f170480d40fb8cfe124205cc0b90a8d03864b49549088d02e607d832b01c2060c0f580b92a6e2f5205cc0fb00e20cac07080b9030606dc06f8185022e48fc1238de10c160acc2248180848f513c6b183db085e159208bc1832a6e061407d832b0306037c08b8de0830b060c15881b701be2f1c0c19537017210dc3d680fb0306037c085801307b6091c58040fb81c2060c06f80fb0a8e061464d949f04a1061630582b30892045c0c0c3610f81045e2bc82b281f7151c0c181b701be0ac45e380e1030607ac05c9537172a004c1eb82510e2232e2070c10b01f6060c2ba80de8173060c06f810b0aee0cac07080fb01721f1a070c18304aa0384a9b852681c3060c12a82b10a8a15dc06f8a2f030203840c288d281c3037c0c18327021618e425695370656045c0708012864f06dc91f418188ca4a5c58096490302129a12ac577064e0cac0c180df0a823384b248a2f2a0609542fc45458aee0c9c195810b0a8a338467392cf00e207ac664835d07f628bc278814d011a3c3447481c08a8b15dc19581830a8a54dc6f0454583060ac42bb80df0a9e0acc2a285798de21b2a2bbc183293e15e42bb80df0a82078c65c45798aee060c06f80fb0c461afc15886eb0e49085604782148aef1eb4129949f030515d605c87248307037c9d181828acb16d4533411783d62f5206fc10b0aea151c2bb856501be060c38b878307f206bc9b293050382045c52f95148aef151c06f85770216060c38b8783055d045e0d78579023a3f7408b8923206915e608f8f5c8aef4e4c0d7807307f23d721fbc3f712e915d607d810b0c2a0ac4b06953a8ad732543a58c9a8ad30f047b7432186423c9a2b3c0d7056230ca2b2c3f9035e0cf22b0c80d07b9155e44c870b281508fe11f87ba8a9f0c9c1958527289e33822a3c10b0a82527c57b4183821627dc0c145418a820cac1938ce48a83180464c45279ba60cac6564519a34612bc7a844918a321242292c68b0e76502c3bf451b9306164228cd2e7096d1236244815488a34b7424643038d06124216ec1cb2b8505e623787d103b205e442b81a900c60b74a7f92c907661f0c31286390b3e20d20bcc1d90f061f440ec944f18ae0c0c0ec944f0fa207d42c5949f1a7e11440ed938d0e2e4e8c9938e011d86105420687351b4e23c488f862102f21a2c6fe8d75195221fc3908225028a5662181c7d103b2513c62b87d103b2527c69f8b5f06064e8c6d340f781ee2c4c0ec949f19821e0c60683032746335a07bc77b03ea07642fb84f10fa233eca4f80f7181a1edc28c850319e621fc5378cf52592335a28cc77b14424b3c67a80af199900f601e80208a270f9c35c845700ea3d9217ec2fd0a260be417990c48a27401c17a900e85fb42e486a82fd201114460fb809a89f71d2caba44e7955e41244874435900a53ac43443e3ab9a4a521e6c5ab13510c762e0849711b50abeab78515098e238211cc08d09663bba01fd2d30daa00fa10bc72b0a2902ae41580ab042e30f411c8c0f087607dc5c083cd18ba1814a6b8c312db630941ea81ec84730f3462e8239055e139c577831d042e30f441581f71702181405386530d9a1b4448a8c4e879b085c61e8193105508e660d949f18b5085e62d882b042e183438b862d0472171c76f84348473201c055421789ce4ea2055cc5b0e2e139c5778c010d7601c40558c5b293e106ca058c1b18620fe4aac40ab81561c5c62d40ab9056316ca058c310f8a1db4a4f8c1b0d7630f40558c5d08563004273808d2ade0f340ba9493078502ae62d80ab0662313a055cc010d7630f462d83e31056513c607860b09ce2bbc19580ab170208e410b86cd24d63092055c82b18b6513c60784e715de02ac60086bb187a0f8ca3a86cd06be527c60d44e798b620ac0fc8c3d09ce303c415944f0869139e41581f5293e2e0460d8451063610d41f28e39189e544c3748c252c0216b221ac7d118b90f2621b843509e105e60bc940507910f4639787d107a1135e213814889ab0d3c2eb41578e76055a269cedf0251134622b8cb286ab105c1aa8480846b08d43e544cd893e47f2261c7530e8e122c0e644c188ae301a0c1cc99030604a217dc417081a0bea25dc62f04b6118c254d17d234e098c8a24077895201da25cc4a90a4d12de2548524892712a4249449189521242246c4a90919006e261801a896b130400d406f80de006a259c51b003512c62dd801a80db01b400d44af8972006a256c5a7003512ae25a801a894b12cc00d44a38962006a250c4af0035127e256801a891712ac00d447d8916006a238c4bb0035118e25b801a88af1a7c00d434987d20d2220ec31d083907560c981d486030fbc18044558872256a07dc10b01f5106ea4a890c86c3103c1b042eb82560baa203c72b0a9d0b3e32682ce85970b2c2c744018c860f721f8c03b16950f7649d82dc879f233c16e430788c60c1a16bc42505ad0f3622a8650878f0ca43ad4165802205921e1c639032607221e0c5b300350ebe0a6845702e20ebc2e6847c875f0f7c0f685bf0f0a26921d1c013235a33921cbc7bf1d0a) (ReplayFast.packedGroup 6 0x1e5c3d943238892514c3df892f0e7625c2177c2ef0646353a1ecc06f02510f2e0dd81b900410ab615691fc82db0ebc0b686b0879312bc2458f6a875f1ae4022925a855b12bc7bb4179ac061c6439b40af815e2d0c2888178815f02bc0bcc3af15b902be0578b2f0136110c1e58aed02f22cf44f283c8815f0ab45a183cb15da026c0578add02f22cf423389ff07910ebe1ec8128855b026c0fb8add015f0f2c57683af167a10bc05782ac87971e0c094417982f20f263e88b5e82f3026c4ff846b16420f241e59685245622040be817916250f66adc878310950b4e30484cb0c5907c6ae1939083a307c458782d303e22c3c0e881dd07b213c41ff8b150b9e4b245868171097e2b941d98b0a87ff057c04d43d983a20f2626981dc83e3026c0f88193163507c60e881dd01360f6458a81f7259213c41e48b0d013607c45378ae487b307440ee8a21013507460e8812887a321d402286b883a30744adc8b0e83a30744169c7d1163507460e882d316150ece23683ce85a7111404d860b259e04a458a82d309d21a5458688f115c907463e88b1b013607441d983d113ea2c321e8c44f14d50ece0e8809b10e620ccb4283d083a316ac1ec84f107662c343b781d087a307ac57243b389e21f442cf8b1b162a0ecc094439f832a3eca1b5c2d302d10b9e95d814a857705c43f042b7a346118c8d342b58b8218b2138ce4728ea1d54498855083b73f24896413fa64e04fc9c6417b85763abc9dc413f82f61eb40ed95b90e2e04fc3c1846708d653b47619531275e1bfc94293c112ea1abc1e842518c8210b2102c06102a9076eadc813f0f060acc44e85c51406063430790e107ea0fe40ed825101861acc92641db8f065b1a0bdc2b3035104fe09f952b035104fe3e8949f073e56e40ed8251027e110c3c187e1104a17d42fe874b02f6030c51282050b9609c415b86cd05ce120415a88f32a3108161cf813f02f656e441285b504090ade417886f105a23ec3d983ff2592102441f924d02e222d436e4205873e076c12880c3144a56e4412874b0c1e481c8e2836b081225aa0bdd5b9104a0e7c0ed82510b6a1d2c09f87ad0eee08140bd87cf0da2481c9a09202840b56e43bb8205073e076c128949f104a1d2c2fe87830fc204fc2e58271105a23ec3d98e510d9a5ac43e742718bea116438b92c92926101441f41dbab721e0c21b82b308a209c415b8889293e076a15bca6f107d076e71788211106183c21b87ad08ea076c15b42718f5a09c43f044958e96181421b85e30f651146adc87d110490e7eadc87830f5a2294380953b0c1e54ac1fa839f23ba158c38b8497096e47948ea88a70cfe114216bc33705ad0e8e2ba91f8831759d4b0d818a8733480c8fc848b23d90b2614993f8850300a413c807683f3482c8f6849f23f101be25981d8808b011403791c30d5619a4333866b00de01142b281f9122a0b248a0828108e60b141ef83a285933234aee8ca505020f7c89c42818f2e487a113c2c901ed06ce55792d680a7014c70f40458aca0a5414f806f0cd6199c1309141097606cc8fc8663106e236496e8f6d22f2479c0229351070212542b18ec30ede47fa0d9c1b3050201bc14f933107323db20d9c66b00de0a7c25d91410aca0a5433386ad04c212948fa91f91eda45e4331883711b228b48fd850d207e06cc34291ff2756089a252d1f51eda12948f34281850215dc335806f228209842b2829f0976199c8fc8663106e236414a8ec51eda45e48f38a2d119247ec81f850b076115de335806f228209842b2829f09761ab433391f90cc620dc96e85c70ac60a5414f806f0aee3dec7a48053092915de2b186ad00de0a54036849523cd0a063569367050201bc76242818cd601bc14f84bb2282159414a86670d5a09841fb84eb050247e47b680731561159603791a289d7141c4ec89ae83f31aac092419d85f2384207bc0f719bd01be35581250cce19a4646866b0d5a245403781f903b212cc09481f5033a2fe430185791bc249cc6a78e810aca342441689410ba107e635686ab0cce049448a81d9096604a40fc86ab0d5a199c09286690cd601bc48a81d9096604a40ce8e5509d61d2c17c44eb824a28349b587d10f021e5c1db921523964dcc87a42f98fa2374a037c125122a323413081d9096613bc27585770f5e452c092891503b213bc3d78ff1096604a48d58ed1025a04c482384911eee12bc03796a5156218ac17982f92302485c4ec88f68af307e40924577825204940fc8129033a04940fa8bf91bc259bc939881f1a9e48ac2b2cc690d32385c50692c90ac915d68f684a11ee515961f88c691c2236dc3f28bf8892b125434391788a9f30fc0b88d8c8a8f14340aa45458fa2385a201c6bd07f50a2e78b849f1e21059e8e18f5d08e2471a057c1730c4216ac057814d07be0a2c0b38403102e1e04b18454180ea06aa26bc3e509ad149e3a483dc892312448fe451d895e480a28cc6470c762e441cb44d5a9824cda25dd6931ed912468f884a11eed04860908cb2888f0764106d1c9041a3f72213cce50e2a076211ac2350f910f6e214842709e10f5e0a7815116ed09ae13584f086c302d48a684ba865714648d2432786720e4c26a42b7856e0c6c457400d801a026a159c467271a0492128c12504a24e8c4274255895a01cc0d54251870206a40f3851c848b))))) (q (q (q (ReplayFast.packedGroup 6 0xb7484580331416470c0cf8e4b064600cc87782f58b124b343b385110ab10b7619181a50332470c93490ee851f0a3c02c806d0d1e0a5c15686b513fa0b6401880330cd217ec3a9855d19fd0b3e036821f816a058c0c740cb843e01b48bd88f7059e032c05a42cf8d3623dc16782dd259249c216ed1a524020a3c8a1810b05da31fcb6e42cf851e07d403682970b620ab435a89fd05b24e6c01885d109fe2a6c3a385032119087e0368323079217cc8fa917b256a1a3c14b82ad22861ad44fe82c10062174427f83991536130c7f58cdf1cc6087a026c04d05e638d48b981751002224402942ad80b24e9a036c06d02620ab417a406d8af20b3ca9881f507921a342ce806d11ea59fcae1908d1ede065487842cf8af20bd4156813105ba0b3a17ac4a507910b7625781311c460f2417a806505ba250c79142f5aa621a34253806d097610b42ef42dd8b3a0b72167d53107921a340fa859d00da23d4b3f95c3017d0ab6a988579055a04cc0368ca0855b54c409783c900da25d2072c2f30126012c08580e522820b0c5588e3323f21cac8fd40e585e6042c722829d006a0af499c832f21de039442c406d80da1a3435b8667275d01b6258806d07ca16b4a9586ab027e49c413082c10216471414f829b07ea0cac15682cf039e1c2c2c5812d22860bd43328fea80db1aac16085ad2a5601b44cc82cf039e1c2c31b812f0f2e0ab2036c5ad2a561aac09f9271096216a40364495920a1252036c2c10076098408591a52d4a47148bd8407053e48147b7806d25d116b62d4859d2ae24c9a0b4c4bf02d1161e72782f304de210c42e8e248a331a240c74509878212b46a185ad1a8d12062c38c42840705d40b88b828377385c634916b0075048e2d881ba8133144415d85b10a9a055428880610a122a54253855109021ee200ec063097e055400e8133057e018428c8a950485007625f81550b8e16042bd809903ea018c096801d0c1211143f5401d82aa12fc39b86e304062b3439a86cd003a141c01281230f791826211908b211e11c4787460786ba0fec0b3454d80c607d409996890aca05540ddc4a727de1a5c3e2409983ea018c2a68133006e036400b81bb013228ca2a6c15500c22a5416f84bf0a99180625f81b08a6714cc2e3454d8b8e15349a744cd899a47c424f920e8bc3468c8d3849f234115be24f90f2899b487426692188487018412142f5a2f60bd490245598bde15642f084e30add128e2888a988647128c19145f38be646922fcc08d03de16da252c12f0bad0f2625283c91ede129425091e8894717e423184a28bf347dc24591ea814f33940538bd489470c8c25191e6854f08ac02282a689bf12ec0dd84de8197032c0c785e914f5032e0c783af019517de29785e0855b0ab490341198bee17e47fc81191f0517e608f811d1ded17de7ec91b902363d6a2fad1c52386122c8e045f3a346122c8d04323a3ea47a424f9200801b0c8c00642d385a600322f8d26d00190ad615a800c8a37146c0064435886a00322f1c80f001917865a8800c855f0abc006431d863a00321f1c3e30019045e08b800c848f091c00640fd81fa00320eac1d500190b7e16f800c8bbf2454006420f841e003204fc09f00191776402800c81df03bc00645dba8a600322ebc8db00190f0e1e1800c8bab260c00645d392aa00322e6d3b10019057e0af800c8b971fa400645c993a200322e2c9ff0019170e3ef800c8b831784006424d849a00322deca6d001916ee4f2800c8b67266c00645b1944200322d7ca2f001916b650c800c8b535bac00645a7947200322ced36b0019163eb64800c8b1723840064579a03600322bbce490019078e0f1800c8327064c006457590d200322b2c5bd0019154e2e1800c8a5b170400645118c0e00320f5c1eb001913a6315800c89a7183400644bf8c16003225dc609001912065c88063108d11aea0586c11131114609880b488931a340c744418a722422095c00d0c1249fc095876a874b48447bc847123fd0dee006939d00624a520f7c1ef001907d60fa800c866b420c188c20d07e50bee2598f6c857718b400642b382ea05cc55382838fa230da132c701031a2cdc4ce90e8847f423c87981992401082e42d800c83ff1fcc18841a9a52a00320c7c6b9008a1ac2092c1730b56433a006c00d024904fe23587b480330064892813f213900664b08283003104fe132827d1e81030e02c92c281370dec729896e809f44f485983a5009d003638b800c809f3cf4136911c801b063c15995b9107e013c04d813f0e661b3401287350cce082c00682bb01861abc25881a903fe184c19a8809031a17243b7823f2216449c37a41a9809e026c39a80c30d5e56e4159818f0576183c09f87330cce082c2208a01031a06a422483f4818756e415983f90c1e013c04d813f0e661b3401287350cce063c10581ff0c26030c17d8809066b4a8c3e286c311e50bee41f820b0fc208fc3b79607066a408a061c04f013604fc159818f0416030c46e8e3108820bec11f8921101106a62a985c921c1063e237804f001a1f440c781a8889323740ff42bb84160aec41f442d89b607a20fbc76102ad013e02795b903ed1026a21888a84071cd4488815483ef042c4a2820283cf07dc0f341138812044c08a90728813401408f8ffe880b0c8478f43ff8a5a20a448284370c0a) (q (ReplayFast.packedGroup 6 0x15942a9932727460a42050c5530aca052406c873301ca527c06140918aa6199c9a686b713b6554c050841701210396098812f0e6e1ccc34486b70cd603ac8d18fe9207e45e4016826301c9036606c85530aca04bc0a481e1042e47da0f0c05b03c1036634e95310291003e39b86cd004a2b3439a851102aa0afc303850727de1a4c099800f000a036437382770caa56520a4c1ef058215942a9859902920b3c35c83b7193201d422b8f810bf243fa167c2c105e21ae40fa81ef05aa47641fd83f9259e12040c8936d059e43fa16ac2f109a213040b9968505fe20bc96788190a82094a0a4c56505b60b5416e82c105e207d40f7830903b210a424084532ca61f446848e1728ca052418f8d4e85bb0b0412942d585b60b04129855300ea0b0417882db03de15942cc8dd918860edc0d58457102a0b5491594650d32349a16dc5530d720b04967809907f60d7416e42d58aa61ae416085650b321bf412982d500ea109c16d83e11eca0b76140805b02450b6e0fa81ef05820efc1fd92cf0dfa094c16a8427118613d422988ed1a06594c0ec42d58d7207bc160828b0bf2120488683b7059f05cc2a242a18e6e1cd43668025062d0a46761934c851f3d1425091768503471c24f91c0847b12fc54241e199424fbc39a41a78012171c964800900ee069c16083f4834f0b044cc8f5d094247020d1c3b9054200644cc84d503e6085203bc009051d010e7a884a1234100a602d89d927dd009e2e380098012132c03d808526f60b0427f83fb06ba1cdc2234009801214b42a985990216009c16081ef03ea004c2118309072a0e442ff842f0b7e39745338043076e208c41088631106013c9d6874f06b209e4014404f87063182023c70104323c6a014c0290cc620e414040278346013c2a982c103ea552c39b83fb06ba13148e187372a96023c83d91c1068a011c013820d193e1fe413c9134804f009c08584b9115a1fd403b832507e608f413541a38582552c1fd835d1eb906860b983d4809f154c02790712a963d440d0918f05820fea004c5530012013e0fa808e8013068c29682c103de013c0d38008809f07d402740098012068c2a981f52a9610241fd835d124a08520d3caaf034e552c1fd404f8aa6002438084230432428a004c29100c615dc25f81a31d9a14b42a9859903ea18043df81f32a9610443a4804f07ea00240f0842320ed07860fa8423059d002614d82db295a0554099800903c10b3e0fa906900260e54184879d1a063764161831b1f4a351c09688b6809f0a44aa581f30aa618040f78063034614b408581a7155e52b415584c5009e0e44841429180c615dc25f81a30aa60fec1ae81f50c02505484189250ff1068e2a9807b010a4dec16081f509fe0fec1ae808f0669013e7b991ed008e009c1458ecd034206540d1852d059e01dc13082c103de0a4488090e521a603ec1fc83fb050209b48878339009e430c1b18c81278a0e6c183813305aa19d2148cecd031a2abc16e9199124a09b4148917485bb09849b68190859f068c0ca81a10fe221f414582dd059e12dc88042dd896e476a167c28b03de1fb496e804726e60c0c90a41a3834606540d08047004e0a2c8f09107237a07bc959918d0d0e09b403b87ed11b24b749a8849307024e22164c55703190a2e14583a2856f0634156d37303210a3e34693af031d0a2e14785070516482c3468733031d0a3e7b991f90a3a0a2c905933121ea3b3414788cb055a06542759090855b3dcc8fc84e90a390a3e76684e927050a2e7b9847123f108fe847849f211108ee1458f12843f48448ff849f23e50696255849f1e25054e215842917e504ee0c688c707e9032e1018bc281230fec4c483f880db0a946598dd91f56351a02bc06d00ae032c09d406d82a601b4224809100ae06941e4409182a601b4048848b02a6015c097823f2079054e02b80b502a6087c231812f2085087e05a8057034b04bc81f4153816a015c065c12f2081015e06580570276054c8d282f302623fac0d291431fa648020d2c05702a6469409d832300b6032c085914d238a11cc483920082a701b40c780dd02a504ee036813a833f28a4942405780da015c09dc0b5012311241e4405780ae024409d806d211606944bf91c28277024402b8323056e422c02d81a5238645348a080cb23ee393c098884122423fa2048c057043e0adc0cf80330646016c09d80210122022c13080cb021647dc33e8520833f015c10f832300b60adc06590ef23ee067c72791c3108204c48a6929d1fd24fb48a0421f847e0a3c877803303de07d496685b11ca5015e03680cb0216122c10f8033047608fc14790ed00ae4e8409d8261004202440bb851923dd0a3e036819f12fe17d211fc06d089108ee10f803308c60f04065804b02160c8c15b8ecb00b60bcc045826103de07d40988fed012605dc90693ef0a0e174c8b992cd0156200c879884511f9087e23180cb0476087c19182b7211e08fc02d81a52756471c908813106c21a148ac8fec843f01b4065823b01ba087c34686890d1617cc18982f30a11087e036818e819701b4065821f22f2118c245917d089245da10fc06d043e0a3c231806d055a0b24347818e85930c8c847823f0d36069416491c6855b01640198a0b055a471c1918ecb033e23dc87981f505e90a3e167805907820a3c19188f703ea) (ReplayFast.packedGroup 6 0x634a76812f100e1bfc0d783f9057a0de40a281e5039a07820f2d0bb21ce3c84864850529bd07860f093071b1a1f446d841e1850630aa0e6c17502e2153c3e88c62817b0ad495580bd258106fe22795d6834b25942ec839f1de1067e2fb8057287e3d640a3418b890a2b4a0c3d3a31d85060e99387170a4905e601787970999058e2b085f081cb11a40728b9082934efc3e2413788d203944234107886e299a07cc4db11964f02074c5df03521724096819e81cf0d44052819b032e3c3a063c12b018d039602d93ef06f64a1206cc0550ed5031e7e481a8818723546d7817118c103069ca81f281730d442398022816707bc31c4091812243b2024c19b009243ec23890f8815b023c4a981f5272102968778f23094243b2050caaf05824b5a048c56f21dd022e93186cd08ba3ac475040338066022c8e6847123a1022e25584a123b1017e11d805f212e128484d405f8476069423890948007000c02f81ef011501d603a825a81170b642db92c92b1501d607284a9093e44fa036c23f2115017e3ee8002808700042e34003800205542c185c680031594000806d0aa6023402f804306de144403a828b2b72000a026cf2321e611c4877400382aa000cb3f804d108d000e04881c902aa23dc79180030251013647b967f1302136c93f891914921c12001c07302e6000c02694eb14c2301a03ac0750aa60004046805f02aa010c0f3836f0aca1444366808b0bd24d3c2ef86cd0e6e02341ec80a100e604345478f530316000c19040a18d9a1cdc094408b80be1b3439b80750aa60004046931307b21544045809180e604a2045cf770f263e0203ac05f000217b401286cd0e6e4c4c485812880db259c021405f8086154cadc86b880b35a5c56580d6808700042a980590d7201b41fd804303f63a9c02f866b29d6494202fc553000201b41fd804303f6110c0b083f90672016435c837d0ec2155a021c06d07f201642b2855300864cc44ba8370808701b41fd92cf07f2154c02c86b90002023402f949f0f56155c58e86670cd20a2c24887af00ea010c05c951f07e101d632491a301722c1a02fc06d07f2119402c92b303ca041c02f406d80b2154c000808d0aca01b447b816306a24cdc3cb849080db154c02c86b900020234036835106ba06bc19c808b03f6119403a92a7269a527cabb8af72345022e2a986b91d4e4c340b08443266e0dd434496c080eb154c000808d00da0d441ae81af0672016435c8465254e4d34a4f957715ee010a036c55300b21ae42b2868d0d6e18fc49640598aa60004046856502aa181c02c8167035e119c032c33911ee521c9e1405987f2154c000808d0c0e05542b2927308ce502c0c8838f0e3a07dc0c181fb036a3a9c0b08443080608d41178674809b3e047ab811d1de5012625084ab21fd00ee4288238806b2bf43e88b0680673d847af849f1ec900be14091c2801f0fe40d780d92385000600086310002144480a800f0aa61594000802f0542048c03282c10262181c96788f7018e03040f786cd290213e401285510762546c75581ff04a6120403a8f2302e601b2017c4bd0d71008e02191a2801f0004096876a800713440b984c0800315942a982c10292028400785f9025e04c40f08059000a008c01a803301d6081c017803b00060b042a98149001e04c4050802f000215942fc81e11f6201640198f9f032e3f741fd92cf025e3e447e88023006a03ac103803b02163f34048826305e62ac47f740018aa60b040a480a1001e15942fc812f0262078402c8023006600d40758207005e00ec00280012196402c00190bd0d0e098c8ac40018aa60b040a480a1001e15942fc812f0262078402c8023006600d40758207005e00ec00280030582154c0a4800f014204c42b281e100b200140118033006a03ac01785f9025e081c01d80012006065c81a83fb259e40a40fa810b01220b9405240018aa6081c085856501260004838804d20d6000e07c865a8003024c02881370002000c3ed88a705da1ffc44785230cb6039c2b684ef02e6014c8bf91830cce4d3201dc49f02161cd406c823f21e617847f69043070204dc0c3800322fa0bb4061402f8aca003c02c803501d600cc011855302920784098812f0bf20284017823f040e17848f590ed207a3f9c024813727da024c48b402f8aca003c02c803501d6081c01980230aa605240f08131025e17e403580a10582042c2cc869d011602b48d090ed096a40f47f390890092225c0498137032e23ec3eb87db23821fdc41b87ff07f602cc058802f068e13bc27681bf043a03a43d9831f007502b615e81cd0cce02b207bc20d01ed022e96783fb06ba470202cc5530292003c2b281e1025e02841608059259e0fec1ae8281151a085a02cc00f0aa605242b281e1026204bc05082c100b2022c0bc8217867e1ada0c3c0931c6905e615180d881171b9c0c340598aa60524056808b00b103661fc81af0501022e31f876102f101662b2800f0aa60524050808b00b2036405686672a61039613d84a881b30784098812f0bf207d4160810b0e6e44dc0758217014a3fbc7f887af01f2036401d40a58586039407b84f1014a45fc87a91ed009a411210bcfd1235203962778226815b039498580ac81cb1cd44518732801f003c0a440d9ac2e0c7c1928cc681430524050800f8aa6159416081f5001e))) (q (ReplayFast.packedGroup 6 0x39e11380511ed902e603b80570aaa124411c800080a31224113807700ae000438b81ef0a2a03cc0738555262212440528051091212847ba802304c2042c11c828f25d208dc05c87091e7108e614a879706a1039e0f780e727460632073c227094201dc02b800104c2122405280e700a20a6c14a8f39051e1c5c11bc4a10912008c0858f751c661454161812d1dd908be860819520d9089e38b8489061508760e281f504064e8c5bc41c5817a01dc25e81c4842f1f443988c62838b10a4237820f0e2e070e9d786cd004a02f4021831909d201dc0de85990e6a1f14a0587cb008a53b43bf870f081a105c36c814329fa1cec26c80610abe180c0a281c51046206410b924d0146070a10bc14507ea26640b281ad094e01ac1a8420f817a015a00cc7170032098420d41e1872a0c2455496b5029e0cb20ddc4371bc1069602180570119051e553854e828312a4134915e810f03b40994031806233a436685de80cf04f40fd40318bbe00c49e0826120c61dac25d927f12460552018c14100ce15e41308001093600c426d84bb0bbe49fc0f0937b003217349c187070a7613143a2912b010e4f6c3768af7228e11e411b414180ce15e401882612bfa173429c8127098a12642ef81e10422021e530812880cf15e413080010936166401884db097607bc16081f500ce06a49bd812d086a4a14a5985cd00321a4c0a08539077e021c89585df04a225341088309072a0edc0a787d10375019e1308001093602dc0d4403184c2069401892a500ce4d6495b40878af24cd433385de8063098401881a50d3612ec2ef866725d60aea018c26103c2069403384bb028e49fc018808709760694033927f00625abc2284147828e0a14892827d04fe3d5a0a3c1471e6e4494143913a834b1dac24793c0828f051c7b2827b1e9d051e13c88268067051c296803282d735fc0b9816b1ac60f94b42882f1032095405e801282d756e4009413d8582079c1b7816b01ae586c09e9515041e09344ee8847281e06945248a1301e20ac421d837f0736548476e41a5880e151a0b5c36f03ce0b042ef92c102d6015417593090e4e06920b5d2c10a1a177c0aa86890e5605ac0c741fd899e0f220d2c45d06de0b0421d80cd25a21b84b0f838482d705ac25d857909b613142ee93cb0a1e1b343338689004a1c3cabc416b86de079c16080d72cea586ca8a820f087607f412692d113ba284c3338407281e1bdc1bf8a49244254841cd938e81a701840ec40bf81a602fc08e81a48227044c0b5420f83ce035c48d9514840f144400082ba80c356e40ec80bd00c2083c1038057275e1b342038667004a1f1410aca010afa1b0c27485ee841f01840fa81d903de081c05e8057293e01dc27480010e2e1a9402287cb28161f143998415081a105c226818d0b361dfca7686ff0e821cec2af820f014a04c41a6420f828a4ab447b897502ca0bf472c8c191a720efc983406183b21e0c03081d9040e080405e949f28065974809938d0e2e4e8c99395d5014a1054206850f2a4e1a2c2cd82b9008a0fe432c82e880c302bc10381d90f064e5c1078061255a4c9a107c207266207643c180bd00e64e8c99393d50b02166c2024207aa6207620ffc557032219bc98d41e58cda055a0f0c5df29d606a20ebc66d0e760e3c3bf41b1875e14643e241a78c06071a0d0d4db0dd2104c399820f0e6d002e0fa800a830f0dbc0c641438a6a14c42e341278a6e14ca07bc565094501de2e38056804f0b9407b40098d12018c9ca800903e610f403b8063272a12fc004868902c6009c15d4077824e018c9ca84bf00121efc206840f28ea07cc3448163047a15dc15a85a90b621adc30083970e7601dc0a1829702620ed44cc831120f5050e0d3908b01720d12093c063272a12fc00487bf0826103420794750d12058c11e857707f60fd4357829f05360a541458057041e0e5c0d885c7034e1dd48a083bd2662008c84582c504d5002603193950d12063c2d485f1001103de22f80f6817b061cadc80bd01f74e8c1fa40dfa5560ad205ec91d0e2e1f2c206940b0f8a061cadc835d01f61e0c2d787350d521a8c05e81e107860634380826501be43240d0919c81f7061cadc93af0b5e07d4a9886a30d5e1cac1fd835d0f8a1f2c20d840d03c203ec376932505a6006410a40fb8b5e061cadc81f52a621aa435783fb0d464ebc39587c50f9610340f0808f0f0603ec2f284e92b0a10342ab818d0396049c098835481f754c435793af0e56106c0c395b906ba0fec35485570b5e07d4047810b0f060ad415d818d099613140a1969903ae3c7407d41e1897e0daa0c3c783030d07360a78b888397155ca7e89db26161dfc3e241af83221f241fc8376830f4c9c0d7852d27461db49c6844d2b7216bc0c383e507a6362c61594a31b19061e0d7852d274606349938187271a103420a87172b724ebca4f81cb021654c40f088070d4650640c184cb07f2158492082bd039a07920e5c717100e1c5ca4f82af274656e41fc81af0a5a0f0c993938d089a103420a85af03f6072caae8162839741d40a281cb260e07044c641e1a71a1134206841527461c5c0d7852d2b724ebca9888070d46060c1fc856106f205140f041afab724ebc2d7949f0af216a415d85e509a61e0c38b938d264e4e8c4d681fb2b0a4f7c20a840d089a061c93792710216) (q (ReplayFast.packedGroup 6 0x469c7f691f7096e410c8be88a70126012c17987fd22e500ae02b84a5099201ec2d3812f026207bc0408085021605640ae80ff00da00b40a0915f2052469483882090096024c015819921960a3425b80f5115204d43ed414188163f5c0bc878f1fb500b602b808500f60204098812f0b4e12940ae80ff00da07d40cb81590992015c892865f03ea042c2d784b7011e22a41a3836d253a00b47eb87991fb100b60168141044103fe2ea926901fd01b6098806d0f3e3faa036c12f00da1e7c820406d821601b43cf917a80db024c13785870f121e7c3c9817724064824903806d24090576024879f238903fe95285af0b1603fc0ae825c832f0da40cac5af011d05e62c6937082b31e7c8fa412b808601142e38511119617bc0a1848681f7154c2ea927681a300dcb4680d081e7015410240d98492399206acf8102aa1e242c083a4816f4f5401487c4816702cc02b81a1259e254428887550a9654240e780090dae24e2059c553010a1abc05a4065835217343b281b9016d012603292c901660124160809a809301942d880b300ca4b243d187a107ce0f4c1ef80d501b20bb40f39579077e03cc29685810b0a15f40d8804906de03ec2e6876b2806389a07dc3d902aa07c447540f3a5920dbc2ea857901e62a0c18e40f383620f6490d40d99926004c28f8d1c81ab0f4c1f280b300ca4b246c840b380ca4b243cb878d0f4202f42d895b91332195c1f283d31b26362c06a89b70166018425991f723fa55c48ff40d583ea2efc7178829092902ce0328a090af10196079806501660b04abc819300a207241f383d307be4b0438180130252324c180851f19b634741b7841d186902ce03280f301370f941e98d9080cb056403280f30256119c1e784810672502c0c887730f461e5c3c683bf07ce0f9412980b301361dcc3bc80d508ce0f3c6f08dd9076e2f54693860501b2104c07d409b8ee61c7c325824b03ee08ac04d82a681f7144422c8699122620b429488210d8e0ccc1a740d98ef203ea06ac339036a110c0b08ea704ea0e4c49f89f90ce902ce24080b305f237641db852b0bfa18842b980d5117a2f544588443248a051458440b39bb637544e080d880cb04ac0798797077e05641d981eb07ca019405980eb9bc22f54aba8dd280cb064423380eb0b5e019401140eb8a2203ac1d7416d954a1b120acc0f3072104ae07983df003e004a07dc71d064d03ceadc87a30f1a4e8c05e8005293e0f941e987831b1a34545538c2b05ce1a62075c55305750366a518c4481ab13f436240b18162008c1d795788163015c0d9808d0046011414f816d00ae18e4256818d018643c2050d4c9045901b636081e480a31cec9a3402382aa02c406a805102aa02c406a81b30122008c06c806d0c7205cc240940b08ce17049ad81fa80db036406a83230b8e010c0aa80a107da0244017819700da15540bc40d9816203540aa95550186024206ac0b10646171c2888155036e0354aaa881301b6197476194ed0d22142c38740d58162008c3c1836f02aa07ac53183d91fd2033e0ec812910a202a40f18928804702c4011815481630554095832302aa04c416081f503de04bc2f0810b008609840678473005e0a4c14c80eb01aa024406c83090406001481e8fe701260b0c01680b10fee1fec46c883d04824fb48c240d98bc205541918043019e11cc01780d5012207bc2cc806b01b20fac0e280e783b2069c00940d9aa62030a06ac3230bc2033c239802f03de0ada067c323058207d40f780d9099a033c06a87810f2e024410f9373005d036619185c7058207d40f780430aaa01b40798091031a039c06c8bb507be0ab401740f38646010c0cb80d5005e053407983eb028d03ce61081731ab9039e19185c703de0b0406784cd0aaa01b40a68043031a036400981ff0e6d0366191854b0aaa055403c813104660b0428892cf127e1d842f795df03f21cdc21340cf8646171c28881550e9203640488e5306a6033a06cc323008616640aa806b01b2371c2a786030f2e00bc0e383eb1ab90366191859902aa01ac0b98aa71876180c3cb802f038e0fac61040d58f4a2dea011c1a901b23f22008c99907ea00ba002c00500461224adc801103d60142057c9511c8e112cb2282c680a3527ca0182008023008c24140058912123400293c10e56177a002c48d004612240fe80430b8e01143528011000a17a40a184870a1d004628881c9071218640284005891a008c2448005036a17b4186850f2cea1cac88d88e5015d0016246848903fa010c2e385110bde13840e780050e764c9a002c48903fa171c288848d008601142f784e108fa008c2af80f30022001406a80fb02ca59d496780e70dfe0434180836703f503ee039848903fa171c24680430d4a09c417d806081ab05640f3816101aa03ec1a84159892213840e787390a7a01140b29675259e056437f8301090505661a380af0516541c33081d102b21b3c49e82cc82b302bcaef81d10da20a2a079c48903fa171c288855f0bde138c01181590171039e03982fb03e6018205cd5b90905014631c858f0391008e113848902aa01440738489044e01dc02b80f32116155405c849122f2008c8a087090f2e470a011c07700ae000413093af0046042c39591fb0a2a537c09682c31fd103ce0738227091201dc02b81ef000201140ca82c90149) (ReplayFast.packedGroup 6 0x84c39d845b03161fe47d482591dca3e6c7d08f991f3a047c1c3404b800600fc2d4800106622544323863b0e2600540f387350b1e10fc23d868d0ed210544da809c802b000c00a403f800616a4000833112a2012c01f86470c7619140bd804f002b07ec39a8015013d013e25f83970d9a163c21f8477004a4b543b4403f92a212fc0b183fb0aee163c21f84770d9a1b5c01f404b92a212fc386871305960fec2bb858f087e11dc366803f8426009401f4041800602f4046402d80064e5a015c52d2a0900a682c9055023a3e5200ac0032025003e00181fa8013020c03e80208007002405e8003058207d40048bd5061214b42d482668007000c00780490052005416081ef1ba6053c1db8dd90c420eb42d083fd10e1000e00185c3001100a600a8453085200b40f781d90c06012402080290026053454e969b1cba208c431800f1c1600ac2e785b50e9e261c25f80630b7a030c07383590a52340ca0585bb04f217bc18d850b0822048445b8d46808310a400a82c1001216c415a84bf2592067453782c10c3500a616081f503de003c01585a9088a16642dd8028802b012c02080150012083c29681c48097012c16081ef0901012e02081ef001e002402585e3009d012e02080150012178c0e2404183de0b0400480bd188500560fa81ef002a2e1a016c2c103de00b402d8041001e30f2020c02d00a60b040f7805b187e012c085804109f60fc202dc01500a600b41608dd9002a016c029804b0582015c1ca405b8012154c2bc40578c4205cc2d5814f0bfe15fc1fe816d2d6a1e1c1394053822e0022025c009017a012a016c015005a012e0fa82c10012045c184402d805a01062ef86e9018a1bbc16081f503de00242d485990a5a11ac014402d8976002415a80bd0af2154c015c429058207bc0278395285a207c91596850a8900a604d80c303c1009e25d8441274900761278052802b02f4004400f8b5e002600181f5001e015c0f782c10012005400e8449004e16049934027801e015c224949f008201142ab9271266201242cc80770e2e25d49c68183089a03240a2802705fa00a497c821d154d00a6065854f02a6070a013c0490b32009c97c8d230fa23522013cc15038a2dd200ec05709d2003c00e857b0b021f2420c8148803b015c0248167002a13a4160800f008223dc00e850d27de1c740999689150e22641a0401d80ae003c47b804902ce1f14a058e950d2e0d041218028802b002402b84e9001e010400a807711ee03a415082a50b92177c93f95db0055005602b800f0af60192004c05709d20074a5c801d00ae003c00a80090e661b34012802705be25d2013c01d002a018c0048028802b0afc00a401d80ae003c224802701320072013c02d0d9a009402b84e9001e1bbc2e6927f028604b44888026805b015c007844909d20b040f796cb082600b42e3897d003900b6007844920320262007c02d0362003a016c02d001f003c0aa402d8582012c9d7872b0082011401686db1401012e16093af0e56000c02483510096502c1fa404b80ee0b040f793af0e560104001804906a20a5414d83eb02760634025812d00d200aa025c077026638dc07686290041010602b8003058207d402086b90086000402593310d1a160497593370cce19aca4f952b035e49c41fc81a28097015c00182c1008601244a383508083015c02182c1000601244a38166807b08bc7a4402d8e661b340128667009216c402b8003005607d40148351010e26e49e08e372442143c54486ff0bd200b4352829b02c60fd4047817f007900b69a683f907f6165c19c83a1277900ae096802980ae1f14001813303ea4a1428a96890081009e94285150892005602b854d0039000e016800f002a12fc5428003034a1adc323868913d5000e007801500c639141608003005a00ac024829f052e1a940b180290b8e04c409780ad004e1cac36b82130a2a0c4c998834302f6520c03f4029801e0a5c14f801500c6000c01585b1016606840608028804f13fc0134029801e000c016802b0092010c6508227025e098414f829723a640dc8b6919102621a048ac8fde802b003c001802d0096199c39580290f961f142068417269a0a7402d80150395016e007804b0cce00ac001872b0f8a1b34012821480974ebc0014029800604bc64e400faa62000e160804b04c207d40158001009201ac042802d0056012c13086b9000612fc0318131025e003c02d93d5046600c401487eb081e10342088445062a0fec11892a12a45003e0258261005a018c35c8049001e00bc2f083fb0be20f742228e5f280e19b403a80312bc60e6a025c02d00961464224830a8097012c03c806d0582012c03c802d0056012403581f5010a12fc0408131046602dc01740858b3224a40ce807b14cd02060258079005600b42e384bf026208cc03182c10102374c67f92c9016e0fd42f08445063616cc6a14081809601e425f8131046607d41608063005a00ac2cc804900d602041ed8a67259202dc1fa85e1088a16cc182408197aa2acc672407b885206ea036c02d0b62048c011404b805600040fa859900d632b41608b950092094c64c806307b6299a016c1ef058207d401585530a5a1664024806b017a0e5418481e104be0eda015c04900ae1294264802b238e015c042807b010204c409785a7094a03fc01584c90216)))) (q (q (ReplayFast.packedGroup 6 0x1d0497640bb82e618842d294a2804b0094044c1fb03ee4f02012c6cd004a06a426d84bb0a5a52cc9c180bb01e6055406680888177136c25d852d035202ec09c8155270601cc71140bb8352136c25d89c5036a02ec07994b2802314b426981a503ce06d496480ef132e1b7c16583a70022257c0a441a5831e02040d2419d83f607dc28a412b86de052c7b640f9892e146c18e81df0059025626985791c8e51d412b89370cda07e4095800d0b2a1a444b1403983524f0494280f9203a23dc04a80f3004200e41524103aba6081a080c18d08ce07b40c893ab0045031e48487c48137026c3b58103018d027e0808170808f13942f74019813e0062002c005008e0062027c005009d00a60148018819f00140ce4003800a000c06740df8006037a075c00501d501ee002807a82d705ac00c40d180060342033c00300cd07f60028480836300140d840b1800a02c205fc0bf003107ee002844883f3000c96b40c3800a030a07bc00301ed029e00280a7003100ee00c80030075039600280e483ef001428c4119823200620edc00303b5063e002818e83eb000c531406f800a01bc00c41f384aa00620f8c005125107be1e6801883db00141e841e98006159a04cc0050131079600183e283c7000c2734139800604e2089c113003103be00280ee80e701cc00c41e180060f0a0eec87b0031076600286a083a3214400c41cf800a08620e5c2d1003107260028422838b000c20f41c3800a13d20e0c0050a2d06ee19e8018837300149e941b3838200620d7c003000a0bba0d5c6110031069e1448018834b001442341a3800a13ca0d0c00306b5067e002839d0031066600189dc832f000ca9c418b94c200620c1c90b003105fe001944882f7000c53e4179878e00620bbc005134200620b8c0030c7105b600181c882c7000c4ac4161800659d20afd5d1003105760028e4282b3532c00c4153800a37920a6c0032091052e0019402828f000cada4143920200620a0c0052825043608680188277565c00c4137800a0bda09ace29003104ce4728018813b000c04e41318006235a044c00301110236001808c825f0ca400c40e381c60062087c10f003102a6054801881af000c06b412d800a1be2095c0050df504a600286f68247001437e407180e2006208ac1150031046e08d8018824300141b2411f800a36da08ec0051ba5042e0028e10820b00146a140ff800a2fb207ec00518d103d60028c3481e3001460f40ed800a310a074c0051a4d004e002801281cf001467240e1800a3422065c005182503260028bd4818b00145d940c1800a2e1a05ec00503b102e60028d4e816f00146f040b38006057a043c087004502be37085de815b001407e40418006171c26d84bb0b9a4e0ca59810528060102052c00508ce154c1e884db048e0ec42a890110bba008c47b8137054a0aa41f585ea8033001400c403f8006079c26d84bb138a0e1407885cd270614d493f80cd027200fa04fc2e11ea9026e80e81a8813309842894093898e02da013c1b9004d021e2b2819e810b01145434015802a1302040c1b5013d01fe00a946880f314b414640778aa618f203ac52d2b4501b625f89c680d300549704065802a301a031c0151971018600a8b9480bb0054656405b8aca50fa02cc015203d006e00a86b8800b1c5c99380032b721e0c9cb80bd00b200142e385810a2a488400a8771039e527c079809c800b000c02e820b0aca0014005859900b6079c0f5932727461db403180612a621a74032814b1182231444d881d003606ac25989b680cb05cc10b814680c7000c02e820b036a09c4057809f0d2e055202ec20b0aca06d418b80f90e69016e2d884d3057601cc02d805d2a62000c0ee81e703d6134c0da801502564cc41fb84e10a0e073c06484f702c226dc4ce83f521b501760c18717264e1cb434b81d680b7000c03981dd00d607ac9d1818d133a029202cc0030171011e0238bf900b2016cb0840599c22011e1a38701011e011c02c8605029a01746f2874d01a602a47d3806303da574c6d54063800632b4a2496ee80bb10c43a6890280b32fb4023c05d00b21d440a883470e02023c02390a311c61bf447f95d310322e542da89ba808f000c3a88151068e1c04047805d00b2230cae98b950b6a01c407090a1008e0724296808c80bb000c02c8751086205b496481c880b30dbc02c83651c5e016e41188b312b901663a8815108620f1419b93c906ae219c5c3881b02e216d42d140538776008a027d5c50a86149c009404b88721522020c535007f14b49e081550d12136c2ee81550dca063a01ad1df0f12476200cc00302510056a4f87830e2e02f400a80190e6a1adc373873280330104389803500321cd201ac0412ab90066001868b0d1a143c28a809d0bd2017402181fc802b005400c87130c8e1cd439986a313b61b9407c4019ab72005400c8031006a30243e88bfc806b000c00a9397000200640188035048a00fc01884db09760054020856b0096140408c92d30421012e00195ee807f00640188015006a136c3e88003048a12ec57b8c7d18ea038c1f284d7101618e438181e90e6500d600180348033000c9cb80152a624ebca7e866702124bac9e5401580820cc42d4803f0096006438b80148033000c25f895102c650542d480010662079c2bb858f087e11ec00c8059011e) (q (ReplayFast.packedGroup 6 0x640078013000a00bc00c80ab02a21d3c01dc0050896000c2e285bb0b660484226817705ad00be00280ed003307ac006808f00da035c0e480bd03a23e7a003c0072cee137a006c00d036a51d472381eb01de0102006c005001a000c0568b7a801b003400283e52c26112c2e29475022216ec2d9844d0d9a032c07880f5026a0d7c44280a310323a640a2802f13a6006201cc53f148900ae0248a66801b02b400740038056000c006804d0072033c1f285cf29c600ec0b7882111061f440708179028605f4009811f0ce202e2026c00d000600ac0de811d016e053c3a5804901d600bc0b8852d01f100e60068003005606f41f2803900261c0404781cf03921f44017810b0b6a167c850852d02e100e60068003005600e4067803b8b6a053c0af87d100c500e600283e5000601ec01580cf0bfe173ca7185b514ce05bc411882100d622cc44187d101fa197406d8039023e50041a581bf02e206bc042813e80734b2404f400d800601ec0158817104250b40674003800a0034001806d01d9003600184bf00560f9401d8013009a17fc2e794e30b6a167c3a781c702de208c0b88073103222cc296803900190136002806d015500ee00280030056584c1ee85f1017a1d243ab860302b224bc4118819116600e41d980aa80730f942e785b5029e150c362816f005e14a40b8852d093a1642001c4bf005606f40248003023a029c07385ff0b6a053c522843314ce208c03988b3009e14ac15a81708007012401581bd24e6067c01c808f039241bc00783f5015a000c06b8f9a807306f401ac3b3001d00be258803a805716bc015402d8f263e1a015c02b014602a40d480bc8057144415d81bd0aca00ac000800e805715940de800f00de01cc0de802b1dde058406d81b1030100ae409801d8362014a000c001036e088c0448127010e00e428689848033045c00540058056074c00e8019005a07c401a80050062018403485af009206a403380d10ed6131c0dd811307de0722002c01d005600140268060800b0074015802d03e200d42d7802f000a004c0b6817303de205440c922b1d12007c171404d803a00ac01681f1006a16bc00296db002500d60168019005e05b40b9801d005607c42cc8049008601cc0f980d9102a206406e80e324563a2417183ed08fe0312017c0190a5a00bc01285de805f00642b2852d003a00ac01681f1000a004c026852d00e601bc01783ef011a0352017c52d00de012401a8581005d0136002801300e601bc00d819d0a3e04aa016c193003a04ca00cc01d005600b42d780190b6a03fa00cc01d026600b42d782bb097e15e400280130baa012401581d3009a006402b83ef07d205fc0cb807502da05cc06c8125021e3eca02bc4390af20aec25f80d30bce16bc02481c123c604dc54d808b08c208d404b8146809b0124038806107de475c08a811b2076019c7f140198032019c0d5402d8b3a01cc258857900de007409980490576475c7bf84bf011a00141f78012803b074c00e802d00ae1594026806b001616640da84d30092036406e819d0126021a026c5650016000402b81b503a6020404481e703aa040405282b3009902062b2800b03a601bc039817302023c9a00ec0570102171c2b181b509a6074c020927300de024404680930296098402491c3207e479c14980e3003a45e2048c0731ed902060e9802d83ce00b2008d4750022171a02ac0730896134c2b481db0342015404a80b0808301042bc405789a60ad400581730c42079c15d85990b5e06d4048844b28ea176c07780810142015cb42806b105e055445f8489093215c40eb852902910286225811d11e216ec0ae409189a60ad4005817303ce0aec2cc85af24e6033c29588f102ba06443b692bf1226038c22980e8811749cc098405782e60284b42403b80e606b2015c02b037a074c02b803b001d00fe3b5928527de05340d4403b807606f40e995790af2022c01f85810ed5022e0d881d303c2177c045817301220394026403f807e0792045c1e3035100ee09c8073096201bc0de80d70326012406986030152071c00980491fc20fbc01d40578056074c0de81570272015c25d81bd24e655e496081310b5e1db438e816d0bbe04b40a0862102e649fc761855b01a25b5c0094057837a074c09180d701a602a49399579026216bc3b6816d017605cc2d5805702a63ed47fd83ff26e63f92015c0af030a061c09c80d3030a04140158057026205b202bc0570b5e042a015c1050c0606140de81d308ba00ac0b681730b560e2c0b5808b1d420fa41f7813d03d100ae0c1845d056210ec24b812900560c3c1d5842082530ac421d8199027a4f2c52b8128820b061409d881f24e648ac098816d00ae1a642d78104826314b424b85d7259204c428d4187815e01cc03781851eda06f40fa806f1fd202a40694185837a074c0abc193001d02e63e880b8819b03340d44139837a04ce0e9800e815f06f4034c1d30af2003cabc92c10d2204cc0348773015d01a638e95790d2200c409c818500d2055a0c2c6f30bbd055e38e95790752055c0c385b9117104ce960871d2af21a44230843b0af2574c23d9373027204cc0e2829b04520ea40ab80c3117104e626d84bb0b9a061438740f3844a115204ec92f12125634079809c81df12fc26d92d30f622532056c813036e15e405685cd0cba) (ReplayFast.packedGroup 5 0x1e003800902ca000400592c1002206c49f780228023001c00481948017001c00485b1011d00260f38000800f00040f3800b001216bc005800706d200041f483ef2b860dbcabc807f26b20014001818b00c9001e00580090b5e005c00380372cee39042e640078016002400b8001002216bc003801f087255e49a38ec300a21d0c9204007ab8600042e592c1000e009c0668020802f00041b7800b001200442d795c32622058c7508349032655e49608ec30372012410680d28023002c00485af00320dcc000836f0016570c988801d01a2005c0c98010802f00641b995c3003a03440008193002d0076000851f000619ecae9838c802f000c00b82aa803300041b7800b0012163c18085af2b860344988801101a206a200bc0450aea13fc26e812c8023001400181a70386048c7da8ef503363f92004c0090362000402183ef0021002e00280010006022c005836d01320dbc032800b06da022c1b980090aca000c00b875d03b1005eab4818f0021002e045800b03620046001804902cd00360028064801700042c7808b00121594ae1807300060efc1f78369003600340058f8a801b01cc258845700c2018c083805c8017001400d856500e6000c00087930f023e349ac836f01561d2c0c58c08801301cc2588003000201247b183ef06da006c0168f88800700140018019001202ac2da80010b1e079c005400980220034004801d00b201e2004c005005e0034008852d003a1cec001800107de00d401d876103ce002400b815b067601dc0a380f3024600aa004c52f0a2201f404183cb001201040238108808312743be818900b500ee00e8035001a0044ab88078806b00342f18010805f004400e8001001e144415a800c802300342d780108057069c0e189268023000400e805108b60044007d4c1001d0076abc8000803316bc006401188720fa423d400f8e024eec21f8168801b000400680f7003a55e2006c00103ce00040c980050962000c055800b800a000c03580c101fa10dc015400386de000600581eb001a16bc00180c9001a002c007801100e6000c0f8806d000213c40978f52802311b40f68eb7010e4fbc1dd8ea8800311b40f6806f0136000405a400f801a000c05981f080170014076800507ca003400180c103fa4b3ca3a8e47089617142dd85b300261b343a4844d024205dc0788425007611d419b81451102220c74c886b109a028c4eb81cb00162854065400d800a00340fe800d000607ac0f8400d800a003400c800f076602ac017800b01be004402a402f8ac611142d985bb0766391c3ab94750cda100406394ed03ae14940d18697013a008a00cc035001f))) (q (ReplayFast.packedGroup 4 0x5d408c803d1e4e09b400d400980020dbc003800300e600440048f128027004c00ac00d0016000c93981dc802700340038003017d0036002800106de004c055851105760014000836f002602ac0f3800d001605ec00185530aca01cc03780c31e4d003600b80150976028c15d800d0a5a0014005800106de55e402881e1031a02ac0f3800301ea05d400c8071003600e4060401b800a0004005836f2af24d1c3a18051032602ac00383d50e96012c60440199e561e4c797400d800a12ec15d800106de005c05580150b8e012425d82bb00020dbc00380032af21604018803300be0034004c3ef0011005e000800b000e16c4abc8051268e1d04b164015802a001c07d8088802b0014000836f0156004e009800500020dbc00381e70006044c0a780c0802704f4000400b8026002c08180008027002c288800103ce0dbc15d85b10aa6004c0d4813d007d004e00280730002079c00180d700de069c7774011800a00041b7800300e6006c00a8f80801f01240d9400b80020dbc000801f000a012405585b5000e0004004800b07da00442ff801300e601c45fd874f0b3e4d742df8c030a5205bc2968593001e4282009c1c700250046002800103ce0302005c00501560024003800300023c3483f811b022a3e7409e90008013001400081e707ad) (q (ReplayFast.packedGroup 2 0x16c42a981e100e655e40d880f500a205d400c4007800a0034009800106de02ac00480070a5a01bc01284fe800f0014001800d002a00041b7800b000e079c0f081932af203d40288175023200a43a581cc80130014000836f0156000c0068013021a005400580070436002429681e12af24b0407a80512802) (ReplayFast.packedGroup 0 0x60004006800e8003001400a801300020dbc0058003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40173 : (runProg 6 (evenMask 217) (s40173,get4 s40173 0) p40173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h56 h60 h64 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40173 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,Z7042,(R u1 Z7 1)⟩,⟨(R u80 Z827 80),Z4395,(R (R Z7748 u34 34) u98 98),(R u80 Z827 80)⟩,⟨(R u29 Z1470 29),Z5201,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z5805,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z180,Z3614,Z7241,Z180⟩,⟨Z1005,(R Z4575 u56 56),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5343,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6278,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3877,(R Z7372 u104 104),Z343⟩,⟨Z1170,Z4790,Z1170,Z1170⟩,⟨(R Z1974 u104 104),Z5494,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R Z6740 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z555,Z4194,(R (R Z7594 u34 34) u98 98),Z555⟩,⟨Z1360,Z5066,Z1360,Z1360⟩,⟨Z2223,(R Z5643 u56 56),Z2223,Z2223⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6857 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7093,(R u65 Z34 65)⟩,⟨Z907,Z4446,Z907,Z907⟩,⟨(R (R u93 Z1499 93) u125 125),Z5236,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2395 45),(R Z5982 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3674,Z7275,Z244⟩,⟨(R Z1036 u88 88),Z4650,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1808 103),(R Z5378 u56 56),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u56 56),(R (R Z6410 u34 34) u98 98),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4006,Z7499,(R Z374 u16 16)⟩,⟨Z1207,Z4817,Z1207,Z1207⟩,⟨(R (R Z2053 u39 39) u56 56),Z5533,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u103 Z2829 103),Z6768,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4235,(R (R (R Z7643 u34 34) u88 88) u98 98),(R u12 Z579 12)⟩,⟨Z1392,Z5095,Z1392,Z1392⟩,⟨(R u12 Z2246 12),Z5674,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6909 u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R (R Z7130 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z957,Z4494,Z957,Z957⟩,⟨(R u93 Z1531 93),Z5263,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6082,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3721,(R Z7324 u104 104),Z286⟩,⟨Z1101,(R Z4694 u56 56),Z1101,Z1101⟩,⟨(R Z1842 u34 34),Z5422,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2708 113),Z6518,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4043,(R (R (R Z7523 u34 34) u98 98) u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z4849,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u34 34),Z5567,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u113 Z2933 113),(R Z6806 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4298 u56 56),(R (R Z7688 u34 34) u98 98),(R Z692 u16 16)⟩,⟨Z1414,Z5128,Z1414,Z1414⟩,⟨Z2273,(R Z5713 u56 56),Z2273,Z2273⟩,⟨(R Z3209 u125 125),Z6950,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7203 u88 88),(R u65 Z127 65)⟩,⟨Z989,Z4531,Z989,Z989⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5299 u56 56),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2527 49),(R Z6187 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z306,Z3799,Z7346,Z306⟩,⟨(R Z1142 u88 88),Z4762,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5457,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,Z6638,Z2770,Z2770⟩⟩,⟨⟨Z504,Z4154,(R (R Z7570 u88 88) u104 104),Z504⟩,⟨Z1342,Z4883,Z1342,Z1342⟩,⟨(R Z2188 u98 98),(R Z5604 u56 56),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2992,(R Z6831 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z756 80),Z4346,Z7713,(R u80 Z756 80)⟩,⟨(R u12 Z1430 12),Z5155,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2312 45),(R Z5748 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R Z6984 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R Z7056 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4403,(R (R Z7752 u34 34) u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),Z5206,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z5838,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3619,(R (R Z7248 u34 34) u98 98),(R Z189 u76 76)⟩,⟨Z1009,Z4594,Z1009,Z1009⟩,⟨Z1765,Z5350,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6358,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z3978,Z7379,Z347⟩,⟨Z1190,Z4799,Z1190,Z1190⟩,⟨(R u103 Z2016 103),(R Z5504 u56 56),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z6751,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z559 u76 76),Z4202,(R Z7608 u104 104),(R Z559 u76 76)⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6866,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R (R (R Z7108 u34 34) u88 88) u98 98),(R u1 Z38 1)⟩,⟨Z922,(R Z4454 u56 56),Z922,Z922⟩,⟨(R u29 Z1503 29),Z5245,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z6030,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3690,Z7309,Z262⟩,⟨(R Z1040 u88 88),Z4656,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨(R Z379 u16 16),Z4022,(R Z7505 u88 88),(R Z379 u16 16)⟩,⟨Z1215,Z4824,Z1215,Z1215⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨(R u127 (R u103 Z2833 103) 127),Z6772,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4240 u56 56),(R (R (R Z7647 u34 34) u88 88) u98 98),(R (R u12 Z588 12) u16 16)⟩,⟨Z1396,Z5100,Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z5688,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6915,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,(R Z7145 u104 104),(R u1 Z99 1)⟩,⟨Z962,(R Z4500 u56 56),Z962,Z962⟩,⟨(R u93 Z1535 93),Z5270,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R Z6122 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3735,(R Z7332 u88 88),Z290⟩,⟨Z1114,Z4703,Z1114,Z1114⟩,⟨Z1854,Z5432,Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R Z6543 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,Z4130,(R (R Z7527 u34 34) u98 98),Z465⟩,⟨Z1315,(R Z4855 u56 56),Z1315,Z1315⟩,⟨(R Z2162 u34 34),Z5575,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2946,(R Z6810 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z696,Z4318,(R (R Z7692 u34 34) u98 98),Z696⟩,⟨Z1418,Z5136,Z1418,Z1418⟩,⟨(R (R Z2293 u76 76) u124 124),Z5720,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6957,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3570,Z7210,Z139⟩,⟨Z993,(R Z4538 u56 56),Z993,Z993⟩,⟨(R u93 Z1593 93),(R Z5308 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6207,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3830,Z7350,(R Z323 u39 39)⟩,⟨Z1146,Z4773,Z1146,Z1146⟩,⟨Z1928,Z5464,Z1928,Z1928⟩,⟨Z2774,(R Z6719 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z508 u76 76),Z4163,(R Z7576 u88 88),(R Z508 u76 76)⟩,⟨Z1347,(R Z4890 u56 56),Z1347,Z1347⟩,⟨Z2199,Z5612,Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z6835,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4352,(R (R Z7734 u34 34) u98 98),(R u80 Z806 80)⟩,⟨Z1440,Z5163,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z5769,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R (R Z6993 u34 34) u98 98) u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,Z7082,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4408 u56 56),(R (R Z7757 u34 34) u98 98),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),Z5217,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z5848 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z194,Z3645,(R (R Z7252 u34 34) u98 98),Z194⟩,⟨Z1019,Z4602,Z1019,Z1019⟩,⟨(R Z1788 u39 39),Z5358,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6378,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3986,(R Z7489 u88 88),Z357⟩,⟨(R Z1196 u88 88),Z4803,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5516,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 Z2818 127),Z6755,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z563 u76 76),Z4211,(R Z7634 u88 88),(R Z563 u76 76)⟩,⟨Z1381,Z5081,Z1381,Z1381⟩,⟨(R Z2237 u111 111),(R Z5659 u56 56),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 Z3062 60),(R (R Z6891 u34 34) u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7113 u88 88),(R u65 Z62 65)⟩,⟨Z930,Z4463,Z930,Z930⟩,⟨(R u29 Z1507 29),Z5251,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6050,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z268,Z3708,Z7314,Z268⟩,⟨(R u93 Z1070 93),Z4666,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5403,Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R Z6458 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u80 Z390 80),Z4030,(R Z7509 u88 88),(R u80 Z390 80)⟩,⟨(R Z1226 u56 56),Z4831,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2115 109),Z5546,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6777,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4258,(R (R Z7660 u88 88) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨(R u60 Z2256 60),Z5696,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 Z3172 64),(R (R Z6922 u34 34) u98 98),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,(R Z7149 u104 104),(R u1 Z103 1)⟩,⟨Z972,Z4515,Z972,Z972⟩,⟨(R u29 Z1555 29),Z5279,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6142,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z294,Z3759,(R Z7337 u88 88),Z294⟩,⟨Z1119,(R Z4716 u56 56),Z1119,Z1119⟩,⟨(R (R Z1867 u98 98) u104 104),Z5438,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2754,(R (R Z6558 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z475 12),Z4138,Z7533,(R u12 Z475 12)⟩,⟨Z1327,Z4862,Z1327,Z1327⟩,⟨Z2174,Z5587,Z2174,Z2174⟩,⟨Z2965,(R (R (R Z6819 u34 34) u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z722,Z4328,Z7699,Z722⟩,⟨(R u60 Z1422 60),Z5142,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2299 45),Z5733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3577,(R (R (R Z7228 u34 34) u88 88) u98 98),(R u12 Z158 12)⟩,⟨Z997,Z4547,Z997,Z997⟩,⟨(R u64 Z1621 64),Z5322,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3859,(R (R Z7355 u34 34) u98 98),Z332⟩,⟨Z1151,Z4779,Z1151,Z1151⟩,⟨(R Z1945 u34 34),Z5471,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2778,Z6724,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z518 12),Z4171,Z7581,(R u12 Z518 12)⟩,⟨Z1352,(R Z4899 u56 56),Z1352,Z1352⟩,⟨Z2211,Z5620,Z2211,Z2211⟩,⟨(R u127 Z3037 127),(R (R Z6842 u34 34) u98 98),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u80 Z813 80),Z4363,(R (R Z7738 u34 34) u98 98),(R u80 Z813 80)⟩,⟨(R Z1460 u76 76),(R Z5179 u56 56),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,(R Z5775 u56 56),Z2329,Z2329⟩,⟨Z3353,(R (R Z6998 u34 34) u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,Z7086,(R u65 Z29 65)⟩,⟨Z900,Z4426,(R Z7773 u104 104),Z900⟩,⟨(R u93 Z1491 93),Z5226,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z5864 u56 56),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3654,(R Z7265 u104 104),(R u65 Z227 65)⟩,⟨Z1029,(R Z4607 u56 56),Z1029,Z1029⟩,⟨(R u103 Z1797 103),(R Z5369 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),Z6390,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z3994,Z7494,Z365⟩,⟨Z1202,(R Z4809 u56 56),Z1202,Z1202⟩,⟨Z2041,Z5523,Z2041,Z2041⟩,⟨(R u127 Z2822 127),Z6759,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u12 Z569 12),Z4226,(R Z7638 u88 88),(R u12 Z569 12)⟩,⟨Z1385,Z5090,Z1385,Z1385⟩,⟨Z2242,Z5667,Z2242,Z2242⟩,⟨(R u60 Z3066 60),Z6904,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R Z7120 u104 104),(R u65 Z67 65)⟩,⟨Z934,Z4486,Z934,Z934⟩,⟨(R u93 Z1527 93),Z5258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6066,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3715,(R Z7320 u88 88),Z281⟩,⟨(R u93 Z1083 93),(R Z4678 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z5413 u56 56),Z1836,Z1836⟩,⟨(R Z2679 u124 124),(R Z6482 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z429,(R Z4035 u56 56),Z7515,Z429⟩,⟨(R u93 Z1281 93),Z4838,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5553,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R (R Z6796 u34 34) u98 98),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4280,(R (R Z7664 u88 88) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,Z5118,Z1410,Z1410⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5708,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6946,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R Z7180 u104 104),(R u65 Z117 65)⟩,⟨Z984,Z4520,Z984,Z984⟩,⟨(R u29 Z1567 29),Z5293,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6162,Z2522,Z2522⟩⟩,⟨⟨Z298,Z3765,(R Z7341 u88 88),Z298⟩,⟨Z1131,Z4755,Z1131,Z1131⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨Z2763,Z6586,Z2763,Z2763⟩⟩,⟨⟨Z492,Z4146,Z7550,Z492⟩,⟨Z1333,Z4869,Z1333,Z1333⟩,⟨(R Z2184 u98 98),Z5598,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2982,(R Z6824 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),Z4335,(R Z7706 u104 104),(R Z747 u16 16)⟩,⟨(R u60 Z1426 60),Z5150,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2304 45),(R Z5739 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3318,(R Z6979 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z173,Z3591,(R Z7235 u88 88),Z173⟩,⟨Z1001,Z4565,Z1001,Z1001⟩,⟨(R u80 Z1644 80),Z5335,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2577 49),Z6258,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3868,(R Z7362 u104 104),(R u103 Z336 103)⟩,⟨Z1158,Z4785,Z1158,Z1158⟩,⟨Z1960,(R Z5477 u56 56),Z1960,Z1960⟩,⟨Z2782,Z6731,Z2782,Z2782⟩⟩,⟨⟨Z531,(R Z4176 u56 56),(R (R (R Z7589 u34 34) u98 98) u104 104),Z531⟩,⟨Z1356,Z5061,Z1356,Z1356⟩,⟨Z2215,(R Z5634 u56 56),Z2215,Z2215⟩,⟨(R u127 Z3043 127),(R (R Z6846 u34 34) u98 98),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u80 Z823 80),Z4382,(R (R (R Z7743 u34 34) u98 98) u104 104),(R u80 Z823 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5188 u56 56),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z5797,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,(R Z7013 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R (R Z7043 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u80 (R Z828 u76 76) 80),Z4398,(R (R Z7749 u34 34) u98 98),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1473 29),Z5202,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),(R Z5807 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z183,Z3615,Z7243,Z183⟩,⟨Z1006,(R Z4576 u56 56),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5345,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z6282,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3878,(R Z7373 u104 104),(R u103 Z344 103)⟩,⟨Z1172,Z4794,Z1172,Z1172⟩,⟨(R Z1975 u98 98),(R Z5495 u56 56),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,Z6741,Z2787,Z2787⟩⟩,⟨⟨Z556,Z4195,(R (R Z7595 u34 34) u98 98),Z556⟩,⟨Z1362,Z5067,Z1362,Z1362⟩,⟨Z2224,Z5645,Z2224,Z2224⟩,⟨(R u60 Z3054 60),(R Z6860 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7095 u88 88),Z35⟩,⟨Z908,Z4450,Z908,Z908⟩,⟨Z1500,Z5237,Z1500,Z1500⟩,⟨Z2435,(R (R Z5990 u34 34) u98 98),Z2435,Z2435⟩⟩,⟨⟨Z247,Z3675,Z7284,Z247⟩,⟨(R Z1037 u88 88),Z4651,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1809 103),Z5380,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,Z6414,Z2660,Z2660⟩⟩,⟨⟨(R Z375 u16 16),Z4007,(R Z7501 u88 88),(R Z375 u16 16)⟩,⟨Z1209,Z4820,Z1209,Z1209⟩,⟨(R (R Z2054 u39 39) u56 56),Z5536,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z6769 u34 34) u98 98),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u12 Z580 12),Z4236,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u12 Z580 12)⟩,⟨Z1393,Z5096,Z1393,Z1393⟩,⟨(R u60 Z2248 60),Z5675,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6910,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R (R Z7131 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z958,Z4495,Z958,Z958⟩,⟨(R u93 Z1532 93),(R Z5264 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6086,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z287,Z3722,Z7327,Z287⟩,⟨Z1107,(R Z4695 u56 56),Z1107,Z1107⟩,⟨Z1843,Z5426,Z1843,Z1843⟩,⟨(R u113 Z2713 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4122,(R (R Z7524 u34 34) u98 98),Z455⟩,⟨(R u93 Z1299 93),Z4850,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,(R Z5568 u56 56),Z2159,Z2159⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4306,(R (R (R Z7689 u34 34) u98 98) u104 104),(R Z693 u16 16)⟩,⟨Z1415,Z5132,Z1415,Z1415⟩,⟨Z2279,Z5715,Z2279,Z2279⟩,⟨(R u127 Z3255 127),Z6952,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R (R Z7205 u34 34) u98 98),(R u65 Z128 65)⟩,⟨Z990,Z4534,Z990,Z990⟩,⟨(R u93 Z1590 93),Z5301,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R Z6194 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3800,Z7347,Z308⟩,⟨(R Z1143 u88 88),(R Z4764 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5459,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,Z6713,Z2771,Z2771⟩⟩,⟨⟨Z505,Z4155,(R Z7571 u88 88),Z505⟩,⟨Z1344,(R Z4885 u56 56),Z1344,Z1344⟩,⟨Z2189,Z5606,Z2189,Z2189⟩,⟨(R Z2993 u124 124),Z6832,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4347,Z7715,(R u80 Z758 80)⟩,⟨(R u60 Z1431 60),Z5158,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),Z5754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,Z6985,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,(R (R Z7058 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4404,(R (R Z7754 u34 34) u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1483 29),Z5212,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z5839 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3620,(R (R (R Z7249 u34 34) u98 98) u104 104),(R Z191 u76 76)⟩,⟨Z1015,Z4595,Z1015,Z1015⟩,⟨Z1773,Z5352,Z1773,Z1773⟩,⟨(R u113 Z2603 113),(R (R Z6362 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3979,Z7381,Z353⟩,⟨Z1192,Z4800,Z1192,Z1192⟩,⟨(R u103 Z2019 103),Z5510,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z2815 127),(R Z6752 u88 88),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4206,Z7612,(R Z560 u76 76)⟩,⟨Z1374,Z5073,Z1374,Z1374⟩,⟨Z2231,Z5656,Z2231,Z2231⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6871,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7110 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z924,(R Z4455 u56 56),Z924,Z924⟩,⟨(R u29 Z1504 29),Z5247,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),Z6034,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z263,Z3691,(R (R Z7310 u34 34) u98 98),Z263⟩,⟨(R Z1041 u88 88),(R Z4658 u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1823,Z5398,Z1823,Z1823⟩,⟨Z2667,Z6434,Z2667,Z2667⟩⟩,⟨⟨Z380,Z4023,(R Z7506 u88 88),Z380⟩,⟨Z1218,Z4827,Z1218,Z1218⟩,⟨(R u45 Z2084 45),Z5542,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6773,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4246,(R (R (R Z7649 u34 34) u88 88) u98 98),(R (R u12 Z590 12) u16 16)⟩,⟨Z1400,Z5103,Z1400,Z1400⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5689 u56 56),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6918,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R Z7146 u104 104),(R u1 Z100 1)⟩,⟨Z967,Z4506,Z967,Z967⟩,⟨(R u93 Z1536 93),(R Z5273 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R (R Z6130 u34 34) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z3737,(R (R (R Z7333 u34 34) u88 88) u98 98),Z291⟩,⟨Z1116,Z4704,Z1116,Z1116⟩,⟨Z1864,Z5433,Z1864,Z1864⟩,⟨(R Z2731 u125 125),(R (R Z6546 u34 34) u98 98),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z470 12),Z4131,(R (R Z7528 u34 34) u98 98),(R u12 Z470 12)⟩,⟨Z1316,Z4857,Z1316,Z1316⟩,⟨Z2165,(R Z5577 u56 56),Z2165,Z2165⟩,⟨(R u60 Z2958 60),Z6812,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4322,(R (R Z7694 u34 34) u98 98),(R u80 Z708 80)⟩,⟨(R u12 Z1419 12),Z5138,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5721 u56 56),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z6959 u88 88),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R (R Z7217 u34 34) u98 98),Z141⟩,⟨Z994,(R Z4539 u56 56),Z994,Z994⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5313,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3842,Z7351,(R Z325 u39 39)⟩,⟨(R Z1147 u88 88),Z4774,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1938,Z5466,Z1938,Z1938⟩,⟨Z2775,Z6720,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),Z4166,(R (R Z7578 u34 34) u98 98),(R Z509 u76 76)⟩,⟨Z1348,Z4892,Z1348,Z1348⟩,⟨Z2206,(R Z5613 u56 56),Z2206,Z2206⟩,⟨(R Z2998 u124 124),(R (R Z6839 u34 34) u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4354 u56 56),(R (R Z7735 u34 34) u98 98),(R u80 Z807 80)⟩,⟨Z1441,Z5173,Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R Z5770 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,(R (R Z6994 u34 34) u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7083 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4414,(R (R Z7760 u34 34) u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1487 93),(R Z5218 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z5853 u56 56),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R (R Z7254 u34 34) u98 98),(R u1 Z195 1)⟩,⟨Z1023,Z4603,Z1023,Z1023⟩,⟨Z1789,(R Z5359 u56 56),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6379,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3988,Z7490,Z359⟩,⟨(R Z1197 u88 88),Z4804,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5517 u56 56),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u103 Z2819 103),(R Z6756 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,Z4215,(R (R Z7635 u88 88) u104 104),Z564⟩,⟨Z1382,Z5083,Z1382,Z1382⟩,⟨(R Z2238 u111 111),Z5661,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6893 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7115 u88 88),(R u65 Z63 65)⟩,⟨Z931,Z4470,Z931,Z931⟩,⟨(R u29 Z1508 29),Z5253,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R Z6054 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z270,Z3710,Z7315,Z270⟩,⟨(R u93 Z1076 93),Z4667,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z5404 u56 56),Z1827,Z1827⟩,⟨(R Z2676 u124 124),(R (R Z6462 u88 88) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4031,(R Z7510 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1227 u56 56),Z4832,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z2116 109),(R Z5547 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6793,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4262,(R (R Z7661 u88 88) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1407,(R Z5111 u56 56),Z1407,Z1407⟩,⟨(R u12 Z2257 12),(R Z5698 u56 56),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3183,Z6925,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7174,(R u1 Z104 1)⟩,⟨Z979,Z4516,Z979,Z979⟩,⟨(R u29 Z1556 29),Z5280,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z6146,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z295,Z3760,(R Z7338 u88 88),Z295⟩,⟨Z1121,Z4752,Z1121,Z1121⟩,⟨(R Z1868 u98 98),(R Z5439 u56 56),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2757 u56 56),(R (R Z6562 u34 34) u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z478,Z4139,Z7534,Z478⟩,⟨Z1328,Z4863,Z1328,Z1328⟩,⟨Z2175,Z5588,Z2175,Z2175⟩,⟨Z2971,(R (R Z6821 u88 88) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z724,Z4330,Z7701,Z724⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5143,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2300 45),(R Z5734 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3280 64),(R Z6973 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3578,(R (R Z7230 u88 88) u104 104),(R u12 Z159 12)⟩,⟨Z998,Z4548,Z998,Z998⟩,⟨(R u64 Z1624 64),(R Z5323 u56 56),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2574 u98 98),(R Z6246 u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u103 Z333 103),Z3860,(R (R Z7356 u34 34) u98 98),(R u103 Z333 103)⟩,⟨Z1154,(R Z4780 u56 56),Z1154,Z1154⟩,⟨(R Z1946 u34 34),Z5474,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2779,Z6725,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z519 12),Z4172,Z7582,(R u12 Z519 12)⟩,⟨Z1353,Z5058,Z1353,Z1353⟩,⟨Z2212,(R Z5621 u56 56),Z2212,Z2212⟩,⟨(R u127 Z3038 127),(R (R Z6843 u34 34) u98 98),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 Z817 80),Z4374,(R (R Z7739 u34 34) u98 98),(R u80 Z817 80)⟩,⟨(R Z1461 u124 124),Z5181,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),Z5777,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z7004,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,Z7088,(R u65 Z30 65)⟩,⟨Z901,Z4431,(R Z7797 u104 104),Z901⟩,⟨(R u93 Z1493 93),Z5228,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,Z5954,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R Z7266 u104 104),(R u65 Z232 65)⟩,⟨Z1030,(R Z4608 u56 56),Z1030,Z1030⟩,⟨(R u103 Z1798 103),Z5371,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),Z6394,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3995,Z7495,Z366⟩,⟨Z1203,Z4811,Z1203,Z1203⟩,⟨Z2043,Z5527,Z2043,Z2043⟩,⟨(R u103 Z2823 103),Z6761,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4227,(R Z7639 u88 88),(R u12 Z573 12)⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨Z2243,(R Z5668 u56 56),Z2243,Z2243⟩,⟨(R u60 Z3067 60),(R Z6905 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7121,(R u65 Z69 65)⟩,⟨Z936,Z4487,Z936,Z936⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6070 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3716,Z7321,Z282⟩,⟨Z1091,(R Z4679 u56 56),Z1091,Z1091⟩,⟨Z1837,Z5419,Z1837,Z1837⟩,⟨(R Z2680 u124 124),(R (R Z6494 u34 34) u98 98),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4036 u56 56),Z7516,(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z4839,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,Z5554,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4290,(R Z7667 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,Z5122,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5710,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z6947 u88 88),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7181,(R u65 Z118 65)⟩,⟨Z985,Z4526,Z985,Z985⟩,⟨(R u93 Z1580 93),(R Z5294 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6171,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z299,Z3773,(R (R Z7343 u34 34) u98 98),Z299⟩,⟨Z1138,Z4758,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5450 u56 56),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2764,Z6590,Z2764,Z2764⟩⟩,⟨⟨Z495,Z4147,Z7555,Z495⟩,⟨Z1335,Z4870,Z1335,Z1335⟩,⟨Z2185,Z5601,Z2185,Z2185⟩,⟨Z2989,(R Z6826 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),Z4336,(R Z7707 u104 104),(R Z748 u16 16)⟩,⟨(R u12 Z1427 12),Z5151,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2306 45),Z5741,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,(R Z6980 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z174,Z3593,(R (R Z7238 u34 34) u98 98),Z174⟩,⟨Z1002,Z4567,Z1002,Z1002⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5336 u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2578 49),Z6266,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3874,Z7364,Z340⟩,⟨Z1160,Z4787,Z1160,Z1160⟩,⟨(R (R Z1971 u98 98) u104 104),Z5479,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2783,Z6732,Z2783,Z2783⟩⟩,⟨⟨Z550,Z4182,(R (R Z7590 u34 34) u98 98),Z550⟩,⟨Z1357,Z5062,Z1357,Z1357⟩,⟨Z2217,Z5638,Z2217,Z2217⟩,⟨(R u127 Z3044 127),(R Z6848 u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4383,(R (R (R Z7744 u34 34) u98 98) u104 104),(R u80 (R Z824 u76 76) 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5195,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),(R Z5798 u56 56),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3378,Z7017,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R Z7045 u104 104),(R u65 Z19 65)⟩,⟨(R u80 (R Z829 u76 76) 80),Z4399,(R (R Z7750 u34 34) u98 98),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1474 29),Z5203,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z5809,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z186,Z3616,Z7244,Z186⟩,⟨Z1007,Z4582,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3879,Z7377,(R u103 Z345 103)⟩,⟨Z1174,(R Z4795 u56 56),Z1174,Z1174⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5499 u56 56),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6748,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z557,Z4198,Z7599,Z557⟩,⟨Z1368,Z5068,Z1368,Z1368⟩,⟨Z2225,(R Z5648 u56 56),Z2225,Z2225⟩,⟨(R u60 Z3055 60),(R Z6861 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z7099 u104 104),(R u1 Z36 1)⟩,⟨Z920,Z4451,Z920,Z920⟩,⟨(R u29 Z1501 29),Z5240,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2443 64),(R Z5998 u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z256,Z3679,Z7307,Z256⟩,⟨(R Z1038 u88 88),Z4654,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1810 103),Z5385,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2661,(R Z6418 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z377 u16 16),Z4008,(R (R (R Z7502 u34 34) u88 88) u98 98),(R Z377 u16 16)⟩,⟨Z1212,Z4821,Z1212,Z1212⟩,⟨(R (R Z2055 u39 39) u56 56),Z5537,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u127 Z2831 127),Z6770,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4238 u56 56),(R (R (R Z7645 u34 34) u88 88) u98 98),(R u12 Z581 12)⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨(R u12 Z2249 12),(R Z5676 u56 56),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3076 60),Z6912,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R (R Z7132 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z959,Z4496,Z959,Z959⟩,⟨(R u93 Z1533 93),Z5266,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6106,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3724,Z7328,Z288⟩,⟨Z1108,(R Z4696 u56 56),Z1108,Z1108⟩,⟨Z1852,(R Z5427 u56 56),Z1852,Z1852⟩,⟨(R u113 Z2714 113),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4123,(R (R Z7525 u34 34) u98 98),Z459⟩,⟨Z1304,Z4853,Z1304,Z1304⟩,⟨(R Z2160 u34 34),Z5572,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u113 Z2939 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4307,(R (R Z7690 u34 34) u98 98),(R Z694 u16 16)⟩,⟨(R u12 Z1416 12),Z5133,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5718,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6953,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,Z7206,(R u65 Z129 65)⟩,⟨Z991,Z4535,Z991,Z991⟩,⟨(R u93 Z1591 93),(R Z5303 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z6198,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,Z3813,Z7348,Z321⟩,⟨(R Z1144 u88 88),Z4769,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5460 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,Z6714,Z2772,Z2772⟩⟩,⟨⟨(R Z506 u76 76),Z4156,(R Z7572 u88 88),(R Z506 u76 76)⟩,⟨Z1345,Z4887,Z1345,Z1345⟩,⟨Z2197,Z5608,Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z6833,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z776 u111 111),Z4350,Z7727,(R Z776 u111 111)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5160,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2315 109),(R Z5757 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z6987,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R Z7060 u104 104),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4406 u56 56),(R (R Z7755 u34 34) u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),Z5213,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z5843 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3642,(R (R Z7250 u34 34) u98 98),(R Z192 u76 76)⟩,⟨Z1017,Z4598,Z1017,Z1017⟩,⟨(R Z1786 u39 39),Z5353,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),Z6366,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3982,Z7383,Z354⟩,⟨Z1193,Z4801,Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z5511,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z6753,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4207,Z7613,(R Z561 u76 76)⟩,⟨Z1377,Z5075,Z1377,Z1377⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6872,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R Z7111 u88 88),(R u1 Z41 1)⟩,⟨Z926,(R Z4456 u56 56),Z926,Z926⟩,⟨(R u29 Z1505 29),Z5248,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),Z6035,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z265,Z3696,Z7311,Z265⟩,⟨Z1042,(R Z4659 u56 56),Z1042,Z1042⟩,⟨Z1824,(R Z5399 u56 56),Z1824,Z1824⟩,⟨Z2670,(R Z6450 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u80 Z381 80),Z4026,(R Z7507 u88 88),(R u80 Z381 80)⟩,⟨Z1222,Z4828,Z1222,Z1222⟩,⟨(R u45 Z2096 45),Z5544,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6774,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4247,(R Z7655 u88 88),(R (R u12 Z591 12) u16 16)⟩,⟨Z1402,Z5105,Z1402,Z1402⟩,⟨(R u60 Z2254 60),Z5693,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3158,(R Z6920 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R Z7147 u104 104),(R u1 Z101 1)⟩,⟨Z969,Z4513,Z969,Z969⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6134,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3756,(R (R Z7335 u88 88) u104 104),Z292⟩,⟨Z1117,(R Z4714 u56 56),Z1117,Z1117⟩,⟨(R (R Z1865 u98 98) u104 104),Z5434,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2734,(R (R Z6550 u34 34) u98 98),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z471 12),Z4134,(R (R Z7529 u34 34) u98 98),(R u12 Z471 12)⟩,⟨Z1321,Z4859,Z1321,Z1321⟩,⟨Z2166,Z5579,Z2166,Z2166⟩,⟨(R u60 Z2959 60),Z6815,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4326,(R Z7697 u104 104),(R u80 Z709 80)⟩,⟨(R u60 Z1420 60),Z5139,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),Z5723,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z6961 u34 34) u98 98),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3574,(R Z7219 u104 104),(R u12 Z150 12)⟩,⟨Z995,(R Z4540 u56 56),Z995,Z995⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5316,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3854,(R (R Z7353 u34 34) u98 98),(R u103 Z330 103)⟩,⟨Z1148,Z4775,Z1148,Z1148⟩,⟨Z1939,Z5467,Z1939,Z1939⟩,⟨Z2776,(R (R Z6721 u34 34) u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z511 u76 76),Z4167,Z7579,(R Z511 u76 76)⟩,⟨Z1349,(R Z4894 u56 56),Z1349,Z1349⟩,⟨Z2209,Z5615,Z2209,Z2209⟩,⟨Z2999,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z811 80),(R Z4355 u56 56),(R (R Z7736 u34 34) u98 98),(R u80 Z811 80)⟩,⟨Z1444,(R Z5174 u56 56),Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z5772,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R (R Z6995 u34 34) u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,Z7084,(R u65 Z27 65)⟩,⟨Z883,Z4415,(R (R Z7761 u34 34) u98 98),Z883⟩,⟨(R u93 Z1489 93),Z5224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z5855,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R Z7257 u104 104),(R u65 Z221 65)⟩,⟨Z1024,Z4604,Z1024,Z1024⟩,⟨(R Z1791 u39 39),Z5366,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6382,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3990,(R (R Z7491 u34 34) u98 98),Z360⟩,⟨(R Z1198 u88 88),Z4806,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5521,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2820,Z6757,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z567 12),Z4218,(R Z7636 u88 88),(R u12 Z567 12)⟩,⟨Z1383,(R Z5084 u56 56),Z1383,Z1383⟩,⟨(R Z2240 u111 111),Z5663,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6901,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R (R Z7118 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z932,Z4471,Z932,Z932⟩,⟨(R u29 Z1509 29),(R Z5254 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6058,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z276,Z3712,Z7316,Z276⟩,⟨(R u93 Z1077 93),Z4675,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5408 u56 56),Z1828,Z1828⟩,⟨Z2677,(R Z6466 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z406,Z4032,(R (R Z7512 u34 34) u98 98),Z406⟩,⟨Z1254,(R Z4834 u56 56),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5549,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6794 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4270,(R (R Z7662 u88 88) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1408,Z5116,Z1408,Z1408⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5700,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3201,Z6927,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R Z7176 u88 88),(R u65 Z115 65)⟩,⟨Z980,Z4518,Z980,Z980⟩,⟨(R u29 Z1564 29),(R Z5281 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6154,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z296,Z3761,(R Z7339 u88 88),Z296⟩,⟨Z1127,Z4753,Z1127,Z1127⟩,⟨(R Z1869 u104 104),Z5444,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2760 u56 56),(R Z6570 u104 104),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z484,Z4142,Z7546,Z484⟩,⟨Z1329,(R Z4864 u56 56),Z1329,Z1329⟩,⟨Z2178,Z5593,Z2178,Z2178⟩,⟨Z2978,(R Z6822 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z745 u16 16),Z4331,Z7702,(R Z745 u16 16)⟩,⟨Z1424,(R Z5144 u56 56),Z1424,Z1424⟩,⟨(R u45 Z2302 45),Z5736,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z6974 u88 88) u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3579,(R Z7231 u88 88),(R u12 Z161 12)⟩,⟨Z999,Z4555,Z999,Z999⟩,⟨(R Z1627 u16 16),Z5325,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2575,Z6251,Z2575,Z2575⟩⟩,⟨⟨Z334,Z3861,(R (R Z7357 u34 34) u98 98),Z334⟩,⟨Z1155,Z4782,Z1155,Z1155⟩,⟨Z1948,Z5475,Z1948,Z1948⟩,⟨Z2780,Z6726,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z522 12),(R Z4174 u56 56),Z7583,(R u12 Z522 12)⟩,⟨Z1354,Z5059,Z1354,Z1354⟩,⟨Z2213,Z5623,Z2213,Z2213⟩,⟨Z3041,(R (R Z6844 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z818 80),Z4378,(R (R (R Z7741 u34 34) u98 98) u104 104),(R u80 Z818 80)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5183 u56 56),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),Z5781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,(R Z7009 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,Z7089,(R u65 Z31 65)⟩,⟨Z904,Z4434,(R Z7805 u104 104),Z904⟩,⟨(R u93 Z1494 93),Z5230,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z5974,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3660,(R Z7269 u104 104),(R u65 Z233 65)⟩,⟨Z1031,Z4614,Z1031,Z1031⟩,⟨Z1799,Z5376,Z1799,Z1799⟩,⟨Z2628,(R Z6402 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z369,Z3998,Z7496,Z369⟩,⟨Z1204,Z4815,Z1204,Z1204⟩,⟨Z2045,(R Z5528 u56 56),Z2045,Z2045⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6766,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u12 Z574 12),Z4231,(R Z7640 u88 88),(R u12 Z574 12)⟩,⟨Z1390,Z5092,Z1390,Z1390⟩,⟨Z2244,Z5670,Z2244,Z2244⟩,⟨(R u60 Z3068 60),Z6906,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3495,(R (R Z7128 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z941,Z4490,Z941,Z941⟩,⟨(R u93 Z1529 93),Z5261,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z6075,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3718,(R (R Z7322 u34 34) u98 98),Z283⟩,⟨Z1095,Z4686,Z1095,Z1095⟩,⟨Z1838,Z5420,Z1838,Z1838⟩,⟨Z2681,Z6498,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),Z4041,Z7517,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z4840,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R Z5555 u56 56),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6801,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4294,(R Z7668 u88 88),Z671⟩,⟨Z1412,(R Z5123 u56 56),Z1412,Z1412⟩,⟨Z2269,Z5711,Z2269,Z2269⟩,⟨(R (R Z3207 u125 125) u128 128),Z6948,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7183,(R u65 Z125 65)⟩,⟨Z986,Z4527,Z986,Z986⟩,⟨(R u93 Z1581 93),Z5296,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3793,Z7344,Z300⟩,⟨Z1139,Z4759,Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5454,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z6594,Z2768,Z2768⟩⟩,⟨⟨Z502,Z4149,(R Z7567 u88 88),Z502⟩,⟨Z1336,(R Z4872 u56 56),Z1336,Z1336⟩,⟨(R Z2186 u98 98),Z5602,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2990,(R (R Z6829 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z750,Z4342,(R Z7709 u104 104),Z750⟩,⟨(R u60 Z1428 60),Z5152,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),(R Z5743 u56 56),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3320,(R (R Z6982 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z177,Z3595,Z7239,Z177⟩,⟨Z1003,Z4571,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5338,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6267,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3875,(R Z7370 u104 104),(R u103 Z341 103)⟩,⟨Z1167,Z4788,Z1167,Z1167⟩,⟨(R (R Z1972 u98 98) u104 104),Z5489,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2784,(R Z6736 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z551,Z4183,(R (R Z7591 u34 34) u98 98),Z551⟩,⟨Z1358,Z5063,Z1358,Z1358⟩,⟨Z2218,(R Z5639 u56 56),Z2218,Z2218⟩,⟨Z3045,Z6852,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4386,(R (R (R Z7745 u34 34) u98 98) u104 104),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1468 29),Z5197,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z5800,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,Z7039,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z7055,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4402,(R (R Z7751 u34 34) u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1476 29),(R Z5204 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R Z5812 u56 56),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3617,Z7245,(R Z188 u76 76)⟩,⟨Z1008,Z4583,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5348 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6354 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3881,Z7378,(R u103 Z346 103)⟩,⟨Z1187,Z4797,Z1187,Z1187⟩,⟨(R u103 Z2015 103),Z5501,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z6750,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z558,Z4199,(R Z7606 u104 104),Z558⟩,⟨Z1369,(R Z5069 u56 56),Z1369,Z1369⟩,⟨Z2229,Z5653,Z2229,Z2229⟩,⟨(R u60 Z3056 60),Z6863,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7107 u88 88),(R u1 Z37 1)⟩,⟨Z921,Z4452,Z921,Z921⟩,⟨(R u29 Z1502 29),(R Z5243 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2449 64),Z6006,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z261,Z3689,(R Z7308 u88 88),Z261⟩,⟨Z1039,Z4655,Z1039,Z1039⟩,⟨Z1815,(R Z5386 u56 56),Z1815,Z1815⟩,⟨Z2664,Z6422,Z2664,Z2664⟩⟩,⟨⟨(R Z378 u16 16),Z4015,(R Z7503 u88 88),(R Z378 u16 16)⟩,⟨Z1213,(R Z4822 u56 56),Z1213,Z1213⟩,⟨(R Z2056 u56 56),(R Z5538 u56 56),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u103 Z2832 103),(R Z6771 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4239 u56 56),(R (R (R Z7646 u34 34) u88 88) u98 98),(R u12 Z585 12)⟩,⟨Z1395,(R Z5098 u56 56),Z1395,Z1395⟩,⟨(R u60 Z2250 60),Z5678,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6914,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R (R Z7134 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z960,(R Z4498 u56 56),Z960,Z960⟩,⟨(R u93 Z1534 93),Z5268,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6118,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3733,Z7330,Z289⟩,⟨Z1111,Z4702,Z1111,Z1111⟩,⟨Z1853,Z5429,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4126,(R (R Z7526 u34 34) u98 98),(R u12 Z460 12)⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨(R Z2161 u34 34),(R Z5573 u56 56),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z2942 u125 125),Z6809,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z695 u16 16),Z4314,(R (R Z7691 u34 34) u98 98),(R Z695 u16 16)⟩,⟨(R u60 Z1417 60),(R Z5134 u56 56),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5719,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6956,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7209,(R u65 Z130 65)⟩,⟨Z992,Z4536,Z992,Z992⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5305,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2549 113),Z6206,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3821,Z7349,(R Z322 u39 39)⟩,⟨(R Z1145 u88 88),Z4772,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨Z2773,Z6715,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u76 76),Z4162,(R Z7575 u88 88),(R Z507 u76 76)⟩,⟨Z1346,Z4889,Z1346,Z1346⟩,⟨Z2198,Z5610,Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z6834,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z805 80),Z4351,(R (R (R Z7733 u34 34) u98 98) u104 104),(R u80 Z805 80)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5161 u56 56),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2317 109),Z5759,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R (R Z6992 u34 34) u98 98),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,Z7064,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4407 u56 56),(R (R Z7756 u34 34) u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),Z5215,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z5845,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3644,(R (R Z7251 u34 34) u98 98),(R Z193 u76 76)⟩,⟨Z1018,Z4599,Z1018,Z1018⟩,⟨(R Z1787 u39 39),Z5357,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z6377,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3983,Z7388,Z356⟩,⟨(R Z1195 u88 88),Z4802,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5512,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2817,(R (R Z6754 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z4210,(R (R (R Z7633 u34 34) u88 88) u98 98),(R Z562 u76 76)⟩,⟨Z1380,Z5079,Z1380,Z1380⟩,⟨(R Z2236 u111 111),Z5658,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u60 Z3060 60),(R Z6889 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7112 u88 88),(R u1 Z43 1)⟩,⟨Z927,Z4462,Z927,Z927⟩,⟨(R u29 Z1506 29),Z5249,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6046,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3707,Z7313,Z267⟩,⟨(R u29 Z1044 29),(R Z4660 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5401,Z1825,Z1825⟩,⟨Z2673,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2673,Z2673⟩⟩,⟨⟨(R u80 Z384 80),Z4027,(R Z7508 u88 88),(R u80 Z384 80)⟩,⟨(R Z1224 u56 56),Z4829,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2110 109),Z5545,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6776,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4254,(R Z7657 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1403,Z5106,Z1403,Z1403⟩,⟨(R u12 Z2255 12),(R Z5694 u56 56),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3169 64),Z6921,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3530,(R Z7148 u104 104),(R u1 Z102 1)⟩,⟨Z970,Z4514,Z970,Z970⟩,⟨(R u29 Z1554 29),Z5278,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R Z6138 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3758,(R Z7336 u88 88),Z293⟩,⟨Z1118,(R Z4715 u56 56),Z1118,Z1118⟩,⟨(R (R Z1866 u98 98) u104 104),Z5436,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2744,(R (R Z6554 u34 34) u98 98),Z2744,Z2744⟩⟩,⟨⟨(R u12 Z472 12),Z4135,Z7532,(R u12 Z472 12)⟩,⟨Z1322,Z4861,Z1322,Z1322⟩,⟨Z2172,(R Z5582 u56 56),Z2172,Z2172⟩,⟨(R u60 Z2962 60),(R Z6818 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4327,Z7698,(R u80 Z712 80)⟩,⟨(R u12 Z1421 12),Z5141,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2298 45),Z5732,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6971 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3575,(R Z7227 u88 88),(R u12 Z156 12)⟩,⟨Z996,Z4546,Z996,Z996⟩,⟨Z1606,Z5318,Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6222,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3858,(R (R (R Z7354 u34 34) u98 98) u104 104),Z331⟩,⟨Z1149,Z4777,Z1149,Z1149⟩,⟨Z1940,(R Z5469 u56 56),Z1940,Z1940⟩,⟨Z2777,(R Z6723 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z512,Z4170,(R Z7580 u104 104),Z512⟩,⟨Z1351,Z4896,Z1351,Z1351⟩,⟨Z2210,Z5618,Z2210,Z2210⟩,⟨(R u60 Z3009 60),(R (R Z6841 u34 34) u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z812 80),Z4362,(R (R Z7737 u34 34) u98 98),(R u80 Z812 80)⟩,⟨Z1450,Z5178,Z1450,Z1450⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5774,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3352,(R (R Z6996 u34 34) u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R (R Z7085 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z894,Z4422,(R (R Z7763 u34 34) u98 98),Z894⟩,⟨(R u93 Z1490 93),Z5225,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z5858 u56 56),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3653,Z7259,(R u65 Z226 65)⟩,⟨Z1025,(R Z4606 u56 56),Z1025,Z1025⟩,⟨(R u103 Z1796 103),Z5368,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z6386,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z3991,Z7492,Z363⟩,⟨(R Z1199 u88 88),Z4807,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5522,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z6758,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u12 Z568 12),Z4219,(R Z7637 u88 88),(R u12 Z568 12)⟩,⟨Z1384,Z5088,Z1384,Z1384⟩,⟨(R Z2241 u111 111),Z5666,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6903,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7119,(R u65 Z66 65)⟩,⟨Z933,Z4479,Z933,Z933⟩,⟨(R u29 Z1510 29),Z5256,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2498 49),(R (R Z6062 u34 34) u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z277,Z3713,Z7318,Z277⟩,⟨(R u93 Z1082 93),Z4676,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5410,Z1835,Z1835⟩,⟨(R Z2678 u124 124),(R Z6470 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4034 u56 56),Z7513,(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z4836,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5552,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6795,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4278,(R (R Z7663 u88 88) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,Z5117,Z1409,Z1409⟩,⟨(R u12 Z2260 12),(R Z5703 u56 56),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3202,Z6929,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,Z7177,(R u65 Z116 65)⟩,⟨Z983,Z4519,Z983,Z983⟩,⟨(R u29 Z1565 29),Z5283,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6158,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z297,Z3763,(R Z7340 u88 88),Z297⟩,⟨Z1128,Z4754,Z1128,Z1128⟩,⟨(R (R Z1870 u98 98) u104 104),Z5445,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2762,Z6578,Z2762,Z2762⟩⟩,⟨⟨Z491,Z4143,Z7547,Z491⟩,⟨Z1330,Z4866,Z1330,Z1330⟩,⟨(R Z2183 u98 98),(R Z5594 u56 56),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2979,(R Z6823 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),Z4334,(R Z7705 u104 104),(R Z746 u16 16)⟩,⟨(R u12 Z1425 12),Z5146,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2303 45),Z5738,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3317,(R Z6975 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z164,Z3589,(R Z7233 u88 88),Z164⟩,⟨Z1000,Z4563,Z1000,Z1000⟩,⟨(R u80 Z1638 80),Z5329,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2576 49),(R (R Z6254 u34 34) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3866,(R (R Z7360 u34 34) u98 98),(R u103 Z335 103)⟩,⟨Z1156,Z4784,Z1156,Z1156⟩,⟨(R Z1949 u34 34),Z5476,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2781,Z6728,Z2781,Z2781⟩⟩,⟨⟨Z524,(R Z4175 u56 56),(R (R Z7588 u34 34) u98 98),Z524⟩,⟨Z1355,Z5060,Z1355,Z1355⟩,⟨Z2214,Z5633,Z2214,Z2214⟩,⟨(R u127 Z3042 127),(R (R Z6845 u34 34) u98 98),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u80 Z819 80),Z4379,(R (R (R Z7742 u34 34) u98 98) u104 104),(R u80 Z819 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5185,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R Z5784 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3372,(R Z7011 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,Z7092,(R u65 Z32 65)⟩,⟨Z906,Z4442,(R Z7809 u104 104),Z906⟩,⟨(R u93 Z1496 93),(R Z5231 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,Z7273,(R u65 Z239 65)⟩,⟨Z1035,Z4615,Z1035,Z1035⟩,⟨Z1800,Z5377,Z1800,Z1800⟩,⟨(R u60 Z2648 60),Z6406,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z372,Z4002,Z7498,Z372⟩,⟨Z1206,Z4816,Z1206,Z1206⟩,⟨Z2048,Z5532,Z2048,Z2048⟩,⟨(R u127 Z2828 127),(R Z6767 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u12 Z575 12),Z4234,(R Z7641 u88 88),(R u12 Z575 12)⟩,⟨Z1391,Z5093,Z1391,Z1391⟩,⟨(R u60 Z2245 60),Z5673,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z6907 u34 34) u98 98),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R (R (R Z7129 u34 34) u98 98) u104 104),Z88⟩,⟨Z954,Z4491,Z954,Z954⟩,⟨(R u93 Z1530 93),Z5262,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z6078,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3719,Z7323,Z285⟩,⟨Z1096,Z4687,Z1096,Z1096⟩,⟨(R Z1840 u34 34),Z5421,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u49 Z2682 49),Z6510,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4042,(R (R Z7522 u34 34) u98 98),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z4845 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u34 34),Z5557,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2928 113),Z6803,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z688,Z4296,(R Z7679 u88 88),Z688⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨Z2270,Z5712,Z2270,Z2270⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6949 u34 34) u98 98),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z7202,(R u65 Z126 65)⟩,⟨Z988,Z4530,Z988,Z988⟩,⟨(R u93 Z1582 93),Z5298,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R Z6186 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z303,Z3794,(R Z7345 u104 104),Z303⟩,⟨Z1140,Z4761,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5455,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z6606 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z503,Z4151,(R (R (R Z7568 u34 34) u88 88) u98 98),Z503⟩,⟨Z1337,Z4874,Z1337,Z1337⟩,⟨(R Z2187 u98 98),Z5603,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2991,Z6830,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z755 80),Z4343,(R Z7710 u104 104),(R u80 Z755 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5153 u56 56),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2308 45),Z5745,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3321,Z6983,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z179,Z3613,(R Z7240 u104 104),Z179⟩,⟨Z1004,Z4572,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5341,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6270,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3876,(R Z7371 u104 104),(R u103 Z342 103)⟩,⟨Z1169,Z4789,Z1169,Z1169⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5490 u56 56),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2785,Z6737,Z2785,Z2785⟩⟩,⟨⟨Z554,Z4190,(R (R Z7592 u34 34) u98 98),Z554⟩,⟨Z1359,Z5064,Z1359,Z1359⟩,⟨Z2219,Z5641,Z2219,Z2219⟩,⟨(R Z3049 u124 124),(R Z6856 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4394,(R (R (R Z7746 u34 34) u98 98) u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1469 29),Z5198,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),(R Z5803 u56 56),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3384,(R Z7041 u88 88),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40173 ok40173)
