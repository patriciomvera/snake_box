import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s20377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918817891968090136) (lf 57349) (lf 57349)) (node (lf 10920940896786378424328) (lf 16845668388) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1089988771729391762) (lf 129757942218856) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9445872513900345131228)) (node (node (lf 9740205152083657170950) (lf 1008893184392364062) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35737953558581) (lf 1130534362850115672) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 8560226106682844512324) (lf 1827027) (lf 1827027)) (lf 3391803)) (node (node (lf 99516339626117) (lf 1135019264605519912) (lf 99516339626117) (lf 99516339626117)) (node (lf 516151) (lf 7674737322161552801800) (lf 516151) (lf 516151)) (lf 1925283) (lf 3449251)) (node (node (lf 237595) (lf 7896107283534492270646) (lf 237595) (lf 237595)) (node (lf 57730333745161) (lf 9002839851673342902292) (lf 57730333745161) (lf 57730333745161)) (lf 1958097) (lf 138546787147840))) (node (node (node (lf 1409359877) (lf 810733698323644444) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 16509747227) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 8560118002699601379364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795)) (node (node (lf 42334217674757) (lf 98966650126366) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362543145) (lf 6789032397843495747592) (lf 4362543145) (lf 4362543145)) (node (lf 6241755165) (lf 9076734941847163109446) (lf 6241755165) (lf 6241755165)) (lf 3227975)) (node (node (lf 87421443301523) (lf 123151745286188) (lf 87421443301523) (lf 87421443301523)) (node (lf 1614019) (lf 9076842994153359736840) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 3506559)) (node (node (lf 1302559) (lf 16912449600) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769540) (lf 9002947939163911618582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389566579) (lf 16913031292))) (node (node (node (lf 11074183301) (lf 10469359644) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025317) (lf 1130531060959739942) (lf 134702591025317) (lf 134702591025317)) (node (lf 729175) (lf 8560262118987189125158) (lf 729175) (lf 729175)) (lf 3440925)) (node (node (lf 10671480967) (lf 138549069316126) (lf 10671480967) (lf 10671480967)) (node (lf 1548443) (lf 114358336749576) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 9076897081329353392216) (lf 15101321375) (lf 15101321375)) (lf 3359063)) (node (node (lf 6715326495144419672198) (lf 1008906378532012078) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1630279) (lf 135249326424076) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 963877533110681628)) (node (node (lf 1466531) (lf 1130485978969063432) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 107764488110136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974935) (lf 8264852997332330070040))) (node (node (node (lf 10134560903) (lf 1008892084880932892) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 1130531062973005892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 9076734934150581715000) (lf 123159866687688) (lf 123159866687688)) (lf 3457321)) (node (node (lf 14161191059) (lf 900819985864507432) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 7969741112153366380552) (lf 4094074925) (lf 4094074925)) (lf 1013431976714764496) (lf 3309923)) (node (node (lf 10330573028832560988168) (lf 900818886352961588) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 40136939708425) (lf 8707601871202370748430) (lf 40136939708425) (lf 40136939708425)) (lf 59930162339885) (lf 4295344163)) (node (node (lf 100066766635142) (lf 1130511268005314572) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791060552) (lf 114362497499206) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986683961) (lf 819738698689396760)))) (node (node (node (node (lf 1138821) (lf 7896107267041817853976) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 16845930564) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852302357) (lf 17181769832) (lf 7852302357) (lf 7852302357)) (lf 210014640652350)) (node (node (lf 10268778629) (lf 900806791724892190) (lf 10268778629) (lf 10268778629)) (node (lf 35737953558553) (lf 1130533264412213352) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 1153035866970128452) (lf 2056403) (lf 2056403)) (lf 3440961)) (node (node (lf 810733704834072708) (lf 98959536537644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819292319) (lf 9002902895471056437256) (lf 12819292319) (lf 12819292319)) (lf 7315726437) (lf 3375485)) (node (node (lf 1269907) (lf 117659958689846) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 7674737328758622568468) (lf 128106595147973) (lf 128106595147973)) (lf 2105581) (lf 13690830883))) (node (node (node (lf 2483134469) (lf 10469310492) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 2097307) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 8707908128071660404772) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 112710479093899) (lf 918821190502973470) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416630964) (lf 7231790284410349322248) (lf 12416630964) (lf 12416630964)) (node (lf 15101304989) (lf 1153040265150922822) (lf 15101304989) (lf 15101304989)) (lf 3375433)) (node (node (lf 100615985504407) (lf 13690830892) (lf 100615985504407) (lf 100615985504407)) (node (lf 1613893) (lf 9076897037348888281096) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 83567380529176)) (node (node (lf 855771350710796430) (lf 117661166649416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560262142083443769480) (lf 127554355527716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 958517) (lf 702645107706527768))) (node (node (node (lf 1105927) (lf 810733699129049116) (lf 1105927) (lf 1105927)) (node (lf 6936804533563976614036) (lf 1130538757541249062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401625) (lf 1153051258119880742) (lf 5973401625) (lf 5973401625)) (lf 3440927)) (node (node (lf 1171593) (lf 4295327784) (lf 1171593) (lf 1171593)) (node (lf 1564827) (lf 135249057988616) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 9076897090125446414440) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391835)) (node (node (lf 1253401) (lf 123151745286190) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 8560117989505461846028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 86865915412510)) (node (node (lf 88255274414891845003001860) (lf 1130504670667014152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 127555697705016) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575) (lf 900803493189976088))) (node (node (node (lf 11208351879) (lf 8265060165114212745244) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091751) (lf 1130538759554515012) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 9076770962947600744504) (lf 778333) (lf 778333)) (lf 3359023)) (node (node (lf 15944596496403) (lf 112155286831144) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389107757) (lf 1153012773199069192) (lf 8389107757) (lf 8389107757)) (lf 1153045214430691536) (lf 3309929)) (node (node (lf 101715094462601) (lf 109963242962996) (lf 101715094462601) (lf 101715094462601)) (node (lf 57730333745223) (lf 1153051256509267982) (lf 57730333745223) (lf 57730333745223)) (lf 16980484331) (lf 13087703092)) (node (node (lf 31338833174565) (lf 1130517865209397262) (lf 31338833174565) (lf 31338833174565)) (node (lf 123709085556937) (lf 135253218738246) (lf 123709085556937) (lf 123709085556937)) (lf 7047159865) (lf 963853888912736280)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 16846028880) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308436063285182484) (lf 17181868148) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 17249042656)) (node (node (lf 1006739467) (lf 1134993975837818910) (lf 1006739467) (lf 1006739467)) (node (lf 3825655833) (lf 140754334580840) (lf 3825655833) (lf 3825655833)) (node (lf 794717) (lf 9003074065242245660740) (lf 794717) (lf 794717)) (lf 3547567)) (node (node (lf 30238247673875) (lf 138546786975788) (lf 30238247673875) (lf 30238247673875)) (node (lf 1441187619047702584) (lf 8707800026287440527368) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693637) (lf 3473789)) (node (node (lf 10478164998020038606868) (lf 13422362688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128106595147913) (lf 118757322850326) (lf 128106595147913) (lf 128106595147913)) (lf 1908945) (lf 1008918473160097827))) (node (node (node (lf 4630814725) (lf 810733698323677212) (lf 4630814725) (lf 4630814725)) (node (lf 93089501971846011145191444) (lf 891802896575283236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1153052357497307172) (lf 135804116066455) (lf 135804116066455)) (lf 3162391)) (node (node (lf 112710479093893) (lf 1134993975837982750) (lf 112710479093893) (lf 112710479093893)) (node (lf 516157) (lf 6124994647185017716744) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 8707836094666878156880) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 118209782161559) (lf 15033172012) (lf 118209782161559) (lf 118209782161559)) (node (lf 97926681079912863791333380) (lf 90169349013516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986864231) (lf 963853888912908312)) (node (node (lf 8191210140077751713934) (lf 123158993305676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758980235) (lf 101166210285606) (lf 13758980235) (lf 13758980235)) (lf 138554908754148) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 819740898383806492) (lf 4764803079) (lf 4764803079)) (node (lf 9002857884217955877012) (lf 1130531062167699512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729161) (lf 8707746009480191049784) (lf 729161) (lf 729161)) (lf 3195173)) (node (node (lf 14026907785) (lf 123151745138728) (lf 14026907785) (lf 14026907785)) (node (lf 2056363) (lf 7969732104954111623176) (lf 2056363) (lf 2056363)) (lf 123710025179345) (lf 3375457)) (node (node (lf 31337759301641) (lf 14362001454) (lf 31337759301641) (lf 31337759301641)) (node (lf 963880284776317062) (lf 7674737324360576057356) (lf 963880284776317062) (lf 963880284776317062)) (lf 13282128667113555558440) (lf 1134993975838007326)) (node (node (lf 1026919682161262724) (lf 1130522262853320712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132676) (lf 108864805060676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805928128694) (lf 810731499300421656))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (node (lf 105015642742935) (lf 1130531063107223622) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 1153049060304551992) (lf 778315) (lf 778315)) (lf 3375413)) (node (node (lf 3556974613) (lf 918844280247222312) (lf 3556974613) (lf 3556974613)) (node (lf 16980091037) (lf 9076626821371245559816) (lf 16980091037) (lf 16980091037)) (lf 1925349) (lf 3162479)) (node (node (lf 119307280490633) (lf 123157382692916) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729796874309) (lf 114359142055956) (lf 57729796874309) (lf 57729796874309)) (lf 7449960495) (lf 963870381587324982)) (node (node (lf 57728185999399) (lf 1130493676355878932) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712333) (lf 129756331606096) (lf 1712333) (lf 1712333)) (lf 1693417238545760312) (lf 810731500105793560)))) (node (node (node (node (lf 1597587) (lf 711654507326717980) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 16846258284) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 8560036937906308562980) (lf 65426915254343) (lf 65426915254343)) (lf 3219847)) (node (node (lf 1155085) (lf 963857187447619614) (lf 1155085) (lf 1155085)) (node (lf 31339638497305) (lf 1130538762775740532) (lf 31339638497305) (lf 31339638497305)) (node (lf 761933) (lf 7969930297422576746566) (lf 761933) (lf 761933)) (lf 3293509)) (node (node (lf 47832447000599) (lf 1135006070465789996) (lf 47832447000599) (lf 47832447000599)) (node (lf 565315) (lf 8560262102494514708488) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3383707)) (node (node (lf 990878240020267148) (lf 1008918473160097856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107668906181) (lf 17181098006) (lf 128107668906181) (lf 128107668906181)) (lf 7986913395) (lf 15033172003))) (node (node (node (lf 13221568645) (lf 1134992876326191132) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573461) (lf 1130504672680280102) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 9002893904764476096550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424537)) (node (node (lf 25840603750407) (lf 9298059819944828796958) (lf 25840603750407) (lf 25840603750407)) (node (lf 11584834534455200006170) (lf 91268592222216) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778327) (lf 9003056057440805912656) (lf 778327) (lf 778327)) (lf 3391829)) (node (node (lf 100615985488007) (lf 1008905279020367918) (lf 100615985488007) (lf 100615985488007)) (node (lf 918844288368394372) (lf 114358605185036) (lf 918844288368394372) (lf 918844288368394372)) (lf 16577798375) (lf 85766403784732)) (node (node (lf 417827) (lf 138552827412566) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 129753513033766) (lf 59928820162629) (lf 59928820162629)) (lf 138554908639412) (lf 6641539518842936737816))) (node (node (node (lf 2617434119) (lf 9297978754052024352796) (lf 2617434119) (lf 2617434119)) (node (lf 65424767508519) (lf 140754334187576) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 9076689898154307928120) (lf 123709622509769) (lf 123709622509769)) (lf 3211559)) (node (node (lf 1543675923) (lf 918833285130780712) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 1153011673687425032) (lf 4362575925) (lf 4362575925)) (lf 141302345474265) (lf 3539297)) (node (node (lf 48929945329673) (lf 1135024762163740718) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 1597480)) (node (node (lf 88859811084653856798556166) (lf 1130537656016338952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 129755526299716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913369) (lf 10200907800))) (node (node (node (lf 9740061028098481635332) (lf 86864505929758) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076626847213796245654) (lf 1130534362313244752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 8560181070686570725444) (lf 1827037) (lf 1827037)) (lf 3408183)) (node (node (lf 99516339626131) (lf 1135017065582231592) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592287) (lf 7969876220142187741192) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 3252619)) (node (node (lf 972861642219094152) (lf 963870381587300406) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259970569) (lf 134150351650836) (lf 57729259970569) (lf 57729259970569)) (lf 17248936173) (lf 524323)) (node (node (lf 57727112224777) (lf 140754333892628) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843409) (lf 129756868477016) (lf 1843409) (lf 1843409)) (lf 2072701) (lf 9297969744653746339864))))) (node (node (node (node (node (lf 286725) (lf 10201071640) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 16845684774) (lf 3154485291) (lf 3154485291)) (node (lf 7852466245) (lf 130857453863016) (lf 7852466245) (lf 7852466245)) (lf 9445872513900345000124)) (node (node (lf 9740205152083657170948) (lf 1134993975837786142) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339772813337) (lf 1130537661385048152) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 8707800059272789360708) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 702645114753925252) (lf 14362001448) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243487) (lf 7969885227341442498568) (lf 4228243487) (lf 4228243487)) (lf 1990851) (lf 3539321)) (node (node (lf 253979) (lf 112162400469046) (lf 253979) (lf 253979)) (node (lf 99135754527523827993837576) (lf 7305793440084505690132) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 17248919785) (lf 13422362659))) (node (node (node (lf 2483101701) (lf 819740897712603164) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 16510050422) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 9076626836764408348708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3547567)) (node (node (lf 42334217805837) (lf 8264952079822667284510) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543129) (lf 7305541231908302716936) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 1153035867104346182) (lf 8389369885) (lf 8389369885)) (lf 3260743)) (node (node (lf 100615582834835) (lf 138546787123244) (lf 100615582834835) (lf 100615582834835)) (node (lf 1630403) (lf 1153049057083326472) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 3539327)) (node (node (lf 10551960965571011592206) (lf 1008923970718318656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7969930299079227113608) (lf 91270471270436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389566579) (lf 1008923977362178134))) (node (node (node (lf 13221666949) (lf 963856087935991836) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025301) (lf 1130533259983028262) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 8707908129171172032550) (lf 6510288983) (lf 6510288983)) (lf 3490077)) (node (node (lf 86871016292486) (lf 8265105202209998159902) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056381) (lf 118756383326216) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1153055659521900632) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 7895918115861830975622) (lf 112155286831150) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12027736550504451858498) (lf 1153012773467504652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16577781959) (lf 1134992876326379548)) (node (node (lf 1351717) (lf 16845438984) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 108863999754296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 974903) (lf 83565836828696))) (node (node (node (lf 11208302727) (lf 1134992876326354972) (lf 11208302727) (lf 11208302727)) (node (lf 93696104703966975552176150) (lf 1130533261996294212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687640) (lf 1153035866164822072) (lf 123159866687640) (lf 123159866687640)) (lf 3391789)) (node (node (lf 14161207443) (lf 12214255656) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 8560036922513145774088) (lf 4094074909) (lf 4094074909)) (lf 1153045214564942040) (lf 3342691)) (node (node (lf 10330573028832560971784) (lf 918833285130879028) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 48933703852103) (lf 1153011674090078222) (lf 48933703852103) (lf 48933703852103)) (lf 68726792233005) (lf 1335342)) (node (node (lf 126456052375714) (lf 1130533258238197772) (lf 126456052375714) (lf 126456052375714)) (node (lf 184723389907016) (lf 118760544075846) (lf 184723389907016) (lf 184723389907016)) (lf 7852597337) (lf 83567179055128)))) (node (node (node (node (lf 1204357) (lf 112160387203096) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 13288824902) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308438262711205956) (lf 135255768875116) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 210014640521278)) (node (node (lf 13490004101) (lf 10603560990) (lf 13490004101) (lf 13490004101)) (node (lf 4362543159) (lf 1130534363923857512) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 8560262135479863541828) (lf 2056395) (lf 2056395)) (lf 3473729)) (node (node (lf 810733705035423876) (lf 4295344172) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819284126) (lf 1153030365385375752) (lf 12819284126) (lf 12819284126)) (lf 7852597349) (lf 3391869)) (node (node (lf 1269899) (lf 123157516910646) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 8560226080294565445652) (lf 110514274869385) (lf 110514274869385)) (lf 1941713) (lf 13690830915))) (node (node (node (lf 4630618117) (lf 963856087935942684) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 2097403) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 9003056033251550101540) (lf 135804250415303) (lf 135804250415303)) (lf 3293449)) (node (node (lf 10537246853) (lf 10603724830) (lf 10537246853) (lf 10537246853)) (node (lf 101717040857240) (lf 7305577260705321746440) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353229) (lf 9003056051943247773766) (lf 16980353229) (lf 16980353229)) (lf 3391821)) (node (node (lf 118208171548823) (lf 963882476215304236) (lf 118208171548823) (lf 118208171548823)) (node (lf 5167980613) (lf 78074720927756) (lf 5167980613) (lf 5167980613)) (lf 7449944167) (lf 918841536568459288)) (node (node (lf 999886538786652302) (lf 123158724870216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 130852890460196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389566517) (lf 702645107840745496))) (node (node (node (lf 1006706695) (lf 7527082315773431414812) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759972) (lf 140754334040102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1153052357631524902) (lf 6510288969) (lf 6510288969)) (lf 3490079)) (node (node (lf 14026924169) (lf 117653515894824) (lf 14026924169) (lf 14026924169)) (node (lf 2056383) (lf 17180983304) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1153052362329145452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440987)) (node (node (lf 13745439023113) (lf 138546787123246) (lf 13745439023113) (lf 13745439023113)) (node (lf 118210990497927) (lf 8707691942095406694412) (lf 118210990497927) (lf 118210990497927)) (lf 7047274537) (lf 10603749406)) (node (node (lf 98967120789636) (lf 1130511267736879112) (lf 98967120789636) (lf 98967120789636)) (node (lf 130306155323589) (lf 129754720993336) (lf 130306155323589) (lf 130306155323589)) (lf 135805189939383) (lf 10200875032))) (node (node (node (lf 13355835527) (lf 9298077833243826683932) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 140754334285892) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 8707908139066776682552) (lf 761939) (lf 761939)) (lf 3457327)) (node (node (lf 1946329107) (lf 524328) (lf 1946329107) (lf 1946329107)) (node (lf 8389107741) (lf 7674674271766769500168) (lf 8389107741) (lf 8389107741)) (lf 843877) (lf 3342697)) (node (node (lf 119307280507017) (lf 7896107282434980642868) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933166964745) (lf 7674521155976508391444) (lf 48933166964745) (lf 48933166964745)) (lf 16980484301) (lf 1135006070465912884)) (node (node (lf 22542605918217) (lf 1130531059349127182) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 17181491270) (lf 14027432137) (lf 14027432137)) (lf 1693418338862825560) (lf 1008889885857529880)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 14496784472) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262308438036) (lf 17181884534) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 3162371)) (node (node (lf 9597722763) (lf 86865713938462) (lf 9597722763) (lf 9597722763)) (node (lf 35737953542185) (lf 1130534364192292972) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 9003083072441500418116) (lf 6510321741) (lf 6510321741)) (lf 3178821)) (node (node (lf 17044108140551) (lf 98960341893164) (lf 17044108140551) (lf 17044108140551)) (node (lf 175926223028284) (lf 9002947931467330224136) (lf 175926223028284) (lf 175926223028284)) (lf 7315693605) (lf 3506557)) (node (node (lf 10478164998020038606860) (lf 1135017065582231616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 119311039013061) (lf 127553416003606) (lf 119311039013061) (lf 119311039013061)) (lf 2105553) (lf 1135019264605519939))) (node (node (node (lf 9463472261) (lf 10469343260) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 1130512369127571492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1153055656032239652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543)) (node (node (lf 918820095354028164) (lf 7527172388865490616350) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499763) (lf 7305586267904576503816) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 9076770976141740277840) (lf 6510338135) (lf 6510338135)) (lf 3211601)) (node (node (lf 100615985488019) (lf 16912449580) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907840344261) (lf 91268860657676) (lf 125907840344261) (lf 125907840344261)) (lf 7449927751) (lf 1008913529116033048)) (node (node (lf 303139) (lf 138552156323916) (lf 303139) (lf 303139)) (node (lf 1053954476615417994) (lf 114360350015526) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1135041812513980596) (lf 8264843990133075312664))) (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424645268) (lf 1130533261190987832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729113) (lf 9076680890955053170744) (lf 729113) (lf 729113)) (lf 3227941)) (node (node (lf 1712269) (lf 819754091852234792) (lf 1712269) (lf 1712269)) (node (lf 2056347) (lf 8560027915313891016712) (lf 2056347) (lf 2056347)) (lf 141302345490649) (lf 3408225)) (node (node (lf 48929945346057) (lf 15033172014) (lf 48929945346057) (lf 48929945346057)) (node (lf 1035937878814244998) (lf 8560226075896518934540) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638257865) (lf 10939121704)) (node (node (lf 1026919682161262724) (lf 1130531058946473992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 114362363281476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1112522164304265398) (lf 819738698689380376))) (node (node (node (lf 1122313) (lf 8265105201110486532124) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 140754334302278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 9076897063737167347768) (lf 778267) (lf 778267)) (lf 3391797)) (node (node (lf 3557007381) (lf 13422362664) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 1153022668803866632) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3285391)) (node (node (lf 119309428007061) (lf 138550545711156) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120437257) (lf 118757188632596) (lf 44535120437257) (lf 44535120437257)) (lf 7449927727) (lf 963877534855512118)) (node (node (lf 57727112241161) (lf 1130504671472320532) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206729) (lf 135253889826896) (lf 15101206729) (lf 15101206729)) (lf 2072827) (lf 7379508360984463310872)))) (node (node (node (node (lf 7158066364012550996100) (lf 7895918118056491204636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 16846274670) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 8707610890496253411364) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 24740957888523) (lf 1008893184392413214) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825639465) (lf 140754334679156) (lf 3825639465) (lf 3825639465)) (node (lf 1024093) (lf 8560226107782356140102) (lf 1024093) (lf 1024093)) (lf 3342661)) (node (node (lf 47832447049751) (lf 963870381587218476) (lf 47832447049751) (lf 47832447049751)) (node (lf 581699) (lf 1153040260990173192) (lf 581699) (lf 581699)) (lf 15638241477) (lf 3408255)) (node (node (lf 990895282651873428) (lf 1135019264605519936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119310502109321) (lf 7305658333195195957270) (lf 119310502109321) (lf 119310502109321)) (lf 16577896691) (lf 15033172035))) (node (node (node (lf 10000375941) (lf 819740897712652316) (lf 10000375941) (lf 10000375941)) (node (lf 103916265447589) (lf 1130511269750145062) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 9076689888258703278118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073)) (node (node (lf 1215988393071165446) (lf 8265060166213724373022) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1564861) (lf 101164197019656) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9076843033735778336848) (lf 6376054815) (lf 6376054815)) (lf 3424597)) (node (node (lf 118208171532423) (lf 100059853537326) (lf 118208171532423) (lf 118208171532423)) (node (lf 8412634141899923931268) (lf 127552744914956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 10469531676)) (node (node (lf 1351843) (lf 138553498501216) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 130853024677926) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 711652308303462424))) (node (node (node (lf 4764917767) (lf 918820090991345692) (lf 4764917767) (lf 4764917767)) (node (lf 65424633258007) (lf 1130512371275055172) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509721) (lf 7969930289725995352120) (lf 123709622509721) (lf 123709622509721)) (lf 3227943)) (node (node (lf 3422740499) (lf 963869282075574312) (lf 3422740499) (lf 3422740499)) (node (lf 4362575917) (lf 6789149491433807593480) (lf 4362575917) (lf 4362575917)) (lf 141302345474257) (lf 3162467)) (node (node (lf 48932092846101) (lf 1135030259721961518) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535120453701) (lf 91268994875406) (lf 44535120453701) (lf 44535120453701)) (lf 15772246187) (lf 117653515862051)) (node (node (lf 88859811120682653817520134) (lf 1130538755527983112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 134153572876356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913337) (lf 963853888912719896))) (node (node (node (lf 9740205143286557491204) (lf 810734797835272222) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651826838) (lf 1130537660848177232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 9002902928456405270596) (lf 1810643) (lf 1810643)) (lf 3424567)) (node (node (lf 86321931657349) (lf 13690830888) (lf 86321931657349) (lf 86321931657349)) (node (lf 532543) (lf 8560172030501967134728) (lf 532543) (lf 532543)) (lf 1892547) (lf 3375481)) (node (node (lf 972878684850667668) (lf 1008906378532094006) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57730333810761) (lf 135249863294996) (lf 57730333810761) (lf 57730333810761)) (lf 1958125) (lf 548928)) (node (node (lf 57728185999369) (lf 16845553686) (lf 57728185999369) (lf 57728185999369)) (node (lf 712787) (lf 134154915053656) (lf 712787) (lf 712787)) (lf 1711436585662906428) (lf 819738699360550936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912883736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654337392778) (lf 16845832248) (lf 128654337392778) (lf 128654337392778)) (node (lf 5973254165) (lf 134155988795496) (lf 5973254165) (lf 5973254165)) (lf 9445872513899808129212)) (node (node (lf 10268778631) (lf 810734797835304990) (lf 10268778631) (lf 10268778631)) (node (lf 3825655861) (lf 1130538760896692312) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 9002947964452679057476) (lf 2056415) (lf 2056415)) (lf 3375425)) (node (node (lf 810733705035423890) (lf 15033172008) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516143) (lf 8560181037701221892104) (lf 516143) (lf 516143)) (lf 8929278100447367282850) (lf 3187075)) (node (node (lf 1286299) (lf 7896125297933001785398) (lf 1286299) (lf 1286299)) (node (lf 114912455614661) (lf 7674728321559367811092) (lf 114912455614661) (lf 114912455614661)) (lf 1941737) (lf 13422362691))) (node (node (node (lf 4630585349) (lf 85766202261532) (lf 4630585349) (lf 4630585349)) (node (lf 29140480991253) (lf 16846340214) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1153022670682914852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 10537246859) (lf 8264961087021922041886) (lf 10537246859) (lf 10537246859)) (node (lf 3825541145) (lf 8559919828922833928200) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 8560262136579375169606) (lf 15101305037) (lf 15101305037)) (lf 3293511)) (node (node (lf 118207768879251) (lf 13422362668) (lf 118207768879251) (lf 118207768879251)) (node (lf 1663171) (lf 1153051256106614792) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 702645109250031640)) (node (node (lf 10551960982613777399830) (lf 112163608428616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 101166076067876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1024117) (lf 1135024762163740739))) (node (node (node (lf 13221798021) (lf 1008892084880785436) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460773) (lf 1130534359494672422) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348761) (lf 9003056034351061729318) (lf 53332287348761) (lf 53332287348761)) (lf 3522845)) (node (node (lf 9597722761) (lf 9298122870339612098590) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 127552476479496) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1153056759033544792) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 7896026202252887867526) (lf 524334) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12027664485213765386246) (lf 7231952416195958210572) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16577781927) (lf 1135014318951071772)) (node (node (lf 29140078370853) (lf 1130493675550572552) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 114361557975096) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 810731499300388888))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 1130534361507938372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374549144) (lf 8560262128882793775160) (lf 119311374549144) (lf 119311374549144)) (lf 3440941)) (node (node (lf 7748434236364146507923) (lf 963870381587218472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 8707610875103090622472) (lf 8389107765) (lf 8389107765)) (lf 1153045214564942032) (lf 3178857)) (node (node (lf 84122774184073) (lf 12080119860) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729796874311) (lf 9002893891570336563214) (lf 57729796874311) (lf 57729796874311)) (lf 13429788191944845590604) (lf 123151745138723)) (node (node (lf 126455045701766) (lf 140754333827084) (lf 126455045701766) (lf 126455045701766)) (node (lf 184724396580936) (lf 127556637229126) (lf 184724396580936) (lf 184724396580936)) (lf 7852597305) (lf 918817891967942680)))) (node (node (node (node (lf 1138823) (lf 7896125281440327368728) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 16845946950) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12544200349672228290580) (lf 135255903092846) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 210014103650366)) (node (node (lf 13490135177) (lf 963857187447603230) (lf 13490135177) (lf 13490135177)) (node (lf 31339772715033) (lf 1130537662458789992) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 1153040265016705092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506497)) (node (node (lf 1237015) (lf 117653515911212) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 7969930263337716285448) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258181) (lf 3416479)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (node (lf 119311039013063) (lf 101165136543766) (lf 119311039013063) (lf 119311039013063)) (lf 17248886993) (lf 13691805772))) (node (node (node (lf 2483200005) (lf 1134992876326158364) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 1130494776941264932) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 8781713118765142343716) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 13758472325) (lf 963857187447767070) (lf 13758472325) (lf 13758472325)) (node (lf 12416630936) (lf 7674512142180183867400) (lf 12416630936) (lf 12416630936)) (node (lf 14832738461) (lf 9076843028238220197958) (lf 14832738461) (lf 14832738461)) (lf 3440973)) (node (node (lf 100615582834823) (lf 1135019264605519916) (lf 100615582834823) (lf 100615582834823)) (node (lf 6778626117) (lf 1152999579327774732) (lf 6778626117) (lf 6778626117)) (lf 7047274567) (lf 10201096216)) (node (node (lf 999903581552459926) (lf 138551887888456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 135250937036836) (lf 1663051) (lf 1663051)) (lf 139104664576181) (lf 6641530511643681980440))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424759956) (lf 1130511270958104632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794713) (lf 7674728341350577111096) (lf 794713) (lf 794713)) (lf 3522847)) (node (node (lf 1712271) (lf 138546786959400) (lf 1712271) (lf 1712271)) (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (lf 1585320401457315920) (lf 3539291)) (node (node (lf 31337759301653) (lf 13690830894) (lf 31337759301653) (lf 31337759301653)) (node (lf 127007083520135) (lf 9076626823570268815372) (lf 127007083520135) (lf 127007083520135)) (lf 7047258153) (lf 13087522846)) (node (node (lf 125356406513826) (lf 1130512367248523272) (lf 125356406513826) (lf 125356406513826)) (node (lf 114912724033677) (lf 135252279214136) (lf 114912724033677) (lf 114912724033677)) (lf 135805928259798) (lf 1008889885857480728))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 1130517868967493702) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 9003056044246666379320) (lf 761931) (lf 761931)) (lf 3277107)) (node (node (lf 29139004497941) (lf 117653516058664) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 8560117987306438590472) (lf 12685058205) (lf 12685058205)) (lf 106994141370981130044981282) (lf 3195245)) (node (node (lf 119309428007063) (lf 112162266251316) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729259986953) (lf 101165002326036) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930598604) (lf 1135014320561684532)) (node (node (lf 57727112241189) (lf 1130533258372415502) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206733) (lf 118761215164496) (lf 15101206733) (lf 15101206733)) (lf 1693418338862694456) (lf 1134990677302951960)))) (node (node (node (node (lf 1204363) (lf 711654505984540700) (lf 1204363) (lf 1204363)) (node (lf 11142112669538808283150) (lf 16846094424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262711091220) (lf 6789149506826970382372) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 3187075)) (node (node (lf 13624254603) (lf 918821190502826014) (lf 13624254603) (lf 13624254603)) (node (lf 35737953542169) (lf 1130537662727225452) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 1153055658179723332) (lf 8389402717) (lf 8389402717)) (lf 3195205)) (node (node (lf 30238650343447) (lf 12080021548) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028280) (lf 9076734907762302648328) (lf 175926223028280) (lf 175926223028280)) (lf 7852564517) (lf 3539325)) (node (node (lf 85837127663780156267462668) (lf 13690830912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107132035269) (lf 129752439291926) (lf 128107132035269) (lf 128107132035269)) (lf 1153052362330144976) (lf 14362001475))) (node (node (node (lf 10000343173) (lf 963856087935975452) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593222676) (lf 1130534359360454692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 8560118003799113007142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277079)) (node (node (lf 1171471) (lf 109961766567966) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 7674521149379438624776) (lf 516147) (lf 516147)) (node (lf 794719) (lf 1153040265822011472) (lf 794719) (lf 794719)) (lf 3244369)) (node (node (lf 118208171532435) (lf 1135024762163740716) (lf 118208171532435) (lf 118208171532435)) (node (lf 112713432342661) (lf 107761535320076) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719) (lf 1134990677303123992)) (node (node (lf 319523) (lf 8265105227498765598796) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 118758396592166) (lf 1679437) (lf 1679437)) (lf 138554908754100) (lf 711652306961285144))) (node (node (node (lf 2617368583) (lf 7896026204447548293148) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 1130537659237564472) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 1153029269094957112) (lf 6510288921) (lf 6510288921)) (lf 3309861)) (node (node (lf 1712265) (lf 98960341893160) (lf 1712265) (lf 1712265)) (node (lf 9224227824150015983770) (lf 8707601867903835865096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 141302345490641) (lf 3490145)) (node (node (lf 48932092846103) (lf 16912449582) (lf 48932092846103) (lf 48932092846103)) (node (lf 8486466154191170060422) (lf 1153052355886694412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108541542600) (lf 109955995164712)) (node (node (lf 1368103) (lf 1130533257969762312) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 118760409858116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 135805122822326) (lf 83567179038744))) (node (node (node (lf 40133852209159) (lf 9298122869240100470812) (lf 40133852209159) (lf 40133852209159)) (node (lf 9076653869361651925158) (lf 1130522267685158992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 7674737355146901635140) (lf 680011) (lf 680011)) (lf 3424565)) (node (node (lf 86321931657363) (lf 963880277192015912) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362592311) (lf 7305793433487435923464) (lf 4362592311) (lf 4362592311)) (lf 1876163) (lf 3342703)) (node (node (lf 119309428007049) (lf 918834384642506806) (lf 119309428007049) (lf 119309428007049)) (node (lf 57730333745221) (lf 127553281785876) (lf 57730333745221) (lf 57730333745221)) (lf 1648378493627318318) (lf 1008906378532012067)) (node (node (lf 31338833158153) (lf 1130533258775068692) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 17181573200) (lf 15101206729) (lf 15101206729)) (lf 2056435) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 8264852999531353325596) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 16375832692) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 9002758795676143108132) (lf 65426915254295) (lf 65426915254295)) (lf 3293443)) (node (node (lf 42333143932939) (lf 1134993975837835294) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825639449) (lf 140754334695542) (lf 3825639449) (lf 3825639449)) (node (lf 761885) (lf 8707800060372300988486) (lf 761885) (lf 761885)) (lf 3162439)) (node (node (lf 84022336846697872777953286) (lf 1008906378532012076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 614467) (lf 8707908112678497615880) (lf 614467) (lf 614467)) (lf 15638241445) (lf 3441023)) (node (node (lf 990895282651873420) (lf 14362001472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595131529) (lf 7674674279463350894614) (lf 128106595131529) (lf 128106595131529)) (lf 16577880275) (lf 15033983072))) (node (node (node (lf 11074117765) (lf 85766202310684) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447573) (lf 1130517866820010022) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 8560226090190170095654) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 1215997189164187654) (lf 117658348077086) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548467) (lf 107761266884616) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 9003056061838852423768) (lf 778271) (lf 778271)) (lf 3490133)) (node (node (lf 118209782210711) (lf 12214255662) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026930679425286276) (lf 129751768203276) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257831) (lf 13087506460)) (node (node (lf 1368227) (lf 1130480481410842632) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 135251071254566) (lf 59928820162573) (lf 59928820162573)) (lf 974963) (lf 7379409281792660979736))) (node (node (node (lf 4765048839) (lf 10469507100) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 1130517868833275972) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 8560226100085774745656) (lf 119311441666201) (lf 119311441666201)) (lf 3309863)) (node (node (lf 10134659219) (lf 1135006070465789992) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 7305658325498614562824) (lf 4362575901) (lf 4362575901)) (lf 141302345441489) (lf 3195235)) (node (node (lf 48932092846089) (lf 819754092523339828) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933166964805) (lf 127552879132686) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 4496818220)) (node (node (lf 88859811120685952352403462) (lf 140754333794312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 135253084520516) (lf 1712209) (lf 1712209)) (lf 7986815065) (lf 1008889885857513496))) (node (node (node (lf 9740205152082650513412) (lf 86865713889310) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653868811560468630) (lf 1130538760359821392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1153030369411907652) (lf 1810635) (lf 1810635)) (lf 3506487)) (node (node (lf 99516339658901) (lf 963882476215304232) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309039) (lf 9002893888271801679880) (lf 4228309039) (lf 4228309039)) (lf 1892515) (lf 3408249)) (node (node (lf 972878684850667656) (lf 7527172402059630149686) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933703852041) (lf 17181081620) (lf 48933703852041) (lf 48933703852041)) (lf 1958121) (lf 1597504)) (node (node (lf 10920724715757726105608) (lf 1130511268676403222) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7718232147) (lf 135254426697816) (lf 7718232147) (lf 7718232147)) (lf 1711436585126035516) (lf 100065759117336))))) (node (node (node (node (node (lf 1106053) (lf 1008889885857677336) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 13154607172) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852466197) (lf 135255500439656) (lf 7852466197) (lf 7852466197)) (lf 9335178535360133824700)) (node (node (lf 13490004103) (lf 86865713922078) (lf 13490004103) (lf 13490004103)) (node (lf 35737953558569) (lf 140754334449752) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 9076734940747651481668) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 810731505810817156) (lf 16912449576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516127) (lf 8707754990291166740488) (lf 516127) (lf 516127)) (lf 1876069) (lf 3219847)) (node (node (lf 1302683) (lf 8265060179407863906358) (lf 1302683) (lf 1302683)) (node (lf 119310502125765) (lf 8560172037099036901396) (lf 119310502125765) (lf 119310502125765)) (lf 17248919761) (lf 13423370312))) (node (node (node (lf 1409392645) (lf 918820090991149084) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412517) (lf 2097179) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 8560262117887677497380) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 13758472331) (lf 900806791725056030) (lf 13758472331) (lf 13758472331)) (node (lf 101717107974297) (lf 81372987424776) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 9002983994349209714758) (lf 16980386013) (lf 16980386013)) (lf 3342663)) (node (node (lf 87421443301511) (lf 1135017065582231596) (lf 87421443301511) (lf 87421443301511)) (node (lf 1728707) (lf 1153052355618258952) (lf 1728707) (lf 1728707)) (lf 16443547813) (lf 83567178965016)) (node (node (lf 10551960982613777399822) (lf 9298077857433082495048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262138234951729288) (lf 114360215797796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8389566517) (lf 5829873772398985314328))) (node (node (node (lf 7231862348606289805445) (lf 1134992876326207516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322458773) (lf 1130537658029604902) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1153049059096592422) (lf 5973401673) (lf 5973401673)) (lf 3359007)) (node (node (lf 1171597) (lf 3087368232) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 129751499767816) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 8781713156148537688168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067)) (node (node (lf 7896026205551422750854) (lf 117653516058670) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12027736542807803314182) (lf 7674674273965792755724) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15503777959) (lf 878301993499017246)) (node (node (lf 88255274378863047984037892) (lf 1130494775062216712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886871693) (lf 118759604551736) (lf 130305886871693) (lf 130305886871693)) (lf 7986896983) (lf 83567179005976))) (node (node (node (lf 10134610055) (lf 112160655638556) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 1130537660042870852) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866572952) (lf 9002983986652628320312) (lf 123159866572952) (lf 123159866572952)) (lf 3457325)) (node (node (lf 1220629) (lf 109955995140136) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 9002758780282980319240) (lf 4094009373) (lf 4094009373)) (lf 1153045214564909264) (lf 3211625)) (node (node (lf 119307280507029) (lf 1135006070465888308) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535120453641) (lf 8707908115977032499214) (lf 44535120453641) (lf 44535120453641)) (lf 13429720636300764741676) (lf 900818886352986164)) (node (node (lf 1035927981061849222) (lf 1130511268139532302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791060552) (lf 134153707094086) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7852466233) (lf 10200924184)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059404) (lf 13959913552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544308438262711205908) (lf 135256305746036) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 17249050849)) (node (node (lf 900803497552822404) (lf 1008893184392396830) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825655849) (lf 1130538761970434152) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 9003056050843736145988) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 17044108140563) (lf 123151745138732) (lf 17044108140563) (lf 17044108140563)) (node (lf 1441187619047702584) (lf 8560226073697495678984) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258149) (lf 3441021)) (node (node (lf 10478020865789331144716) (lf 8265105215404137693238) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 119310502125705) (lf 108861718052886) (lf 119310502125705) (lf 119310502125705)) (lf 2105577) (lf 963882476215304259))) (node (node (node (lf 4630683653) (lf 85764994334748) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 1130504672546062372) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1153051257985663012) (lf 135804250415255) (lf 135804250415255)) (lf 3244303)) (node (node (lf 13758603405) (lf 1008893184392560670) (lf 13758603405) (lf 13758603405)) (node (lf 12416614552) (lf 8559955857719852957704) (lf 12416614552) (lf 12416614552)) (node (lf 16980353181) (lf 8560262142076933308496) (lf 16980353181) (lf 16980353181)) (lf 3457357)) (node (node (lf 118207768879239) (lf 14362001452) (lf 118207768879239) (lf 118207768879239)) (node (lf 5167947781) (lf 7674521151578461880332) (lf 5167947781) (lf 5167947781)) (lf 7047274535) (lf 13087473688)) (node (node (lf 999903581552459918) (lf 117661435084876) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15772262603) (lf 17181212708) (lf 15772262603) (lf 15772262603)) (lf 139104664461493) (lf 702645109048705048))) (node (node (node (lf 2617319431) (lf 9297969746852769595420) (lf 2617319431) (lf 2617319431)) (node (lf 9002839869819446395028) (lf 1130517868027969592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 8560172056890246201400) (lf 6510288921) (lf 6510288921)) (lf 3178789)) (node (node (lf 1155209) (lf 117653515911208) (lf 1155209) (lf 1155209)) (node (lf 2056371) (lf 6789140484234552836104) (lf 2056371) (lf 2056371)) (lf 1585320401323098192) (lf 3318163)) (node (node (lf 48929945346069) (lf 1008918473160097838) (lf 48929945346069) (lf 48929945346069)) (node (lf 1035945575462789314) (lf 1153022669072302092) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7047028777) (lf 963857187447791646)) (node (node (lf 125355399856260) (lf 1130517864806744072) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886822541) (lf 17181376568) (lf 130305886822541) (lf 130305886822541)) (lf 135805928259766) (lf 83565971079192))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 1130522267014070342) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 9076843020541638803512) (lf 778323) (lf 778323)) (lf 3326259)) (node (node (lf 1946361877) (lf 123151745286184) (lf 1946361877) (lf 1946361877)) (node (lf 16980091061) (lf 8707691939896383438856) (lf 16980091061) (lf 16980091061)) (lf 1892581) (lf 3244397)) (node (node (lf 101715094446217) (lf 117659824472116) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933703852101) (lf 107762072190996) (lf 48933703852101) (lf 48933703852101)) (lf 1957999) (lf 13087719478)) (node (node (lf 31338833174537) (lf 16845537300) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206733) (lf 127557308317776) (lf 15101206733) (lf 15101206733)) (lf 1693418338057388088) (lf 6715425574329711493144)))) (node (node (node (node (lf 1335443) (lf 711654506118758428) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 16846225512) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7969741127546529169444) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 7453250302387237781643) (lf 10603577374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543157) (lf 1130537662861443182) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 1153056757691367492) (lf 6510321693) (lf 6510321693)) (lf 3227973)) (node (node (lf 47830836387863) (lf 1008905279020367916) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926223011896) (lf 1153035862943596552) (lf 175926223011896) (lf 175926223011896)) (lf 6778560549) (lf 3359103)) (node (node (lf 846763051944411276) (lf 963882476215304256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912455598217) (lf 135249997512726) (lf 114912455598217) (lf 114912455598217)) (lf 1990771) (lf 14362894422))) (node (node (node (lf 11074084997) (lf 1008892084880769052) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573477) (lf 1130537657895387172) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 1153022670817132582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408153)) (node (node (lf 25840603750411) (lf 7896107270340352737310) (lf 25840603750411) (lf 25840603750411)) (node (lf 417835) (lf 90169080578056) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 8707908152260916215888) (lf 6510338079) (lf 6510338079)) (lf 3375445)) (node (node (lf 118209782145171) (lf 12080021550) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026932878649893058) (lf 108861046964236) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 6912794663) (lf 85766403620892)) (node (node (lf 352291) (lf 123159664394326) (lf 352291) (lf 352291)) (node (lf 44535388921925) (lf 127554489745446) (lf 44535388921925) (lf 44535388921925)) (lf 134706416615604) (lf 711652307095502872))) (node (node (node (lf 4764852231) (lf 8264961085922410414108) (lf 4764852231) (lf 4764852231)) (node (lf 31339772698647) (lf 1130538758749208632) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 7674737348549831868472) (lf 5973286937) (lf 5973286937)) (lf 3162407)) (node (node (lf 114358739894408) (lf 900818886352863272) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548349) (lf 9002749773083725561864) (lf 1548349) (lf 1548349)) (lf 123709890961617) (lf 3514795)) (node (node (lf 31337759285257) (lf 1008923970718318638) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575395639430) (lf 82472901722126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449976939) (lf 1335336)) (node (node (lf 30239724216359) (lf 1130534357481406472) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132620) (lf 127556503011396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986913385) (lf 918817891967926296))) (node (node (node (lf 40134926082057) (lf 86864371712030) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925142) (lf 1130531063778312272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 7969885260326791331908) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3359031)) (node (node (lf 99516071190675) (lf 1008916274136809512) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592303) (lf 7674728314962298044424) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3482023)) (node (node (lf 828746454143238280) (lf 12214337590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166948361) (lf 129752305074196) (lf 48933166948361) (lf 48933166948361)) (lf 16040935654) (lf 1135007169977540662)) (node (node (lf 57728185999397) (lf 1130537656821645332) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712329) (lf 127557845188696) (lf 1712329) (lf 1712329)) (lf 2056427) (lf 8264952076524132401176)))) (node (node (node (node (lf 872488965) (lf 85764994301980) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 16846323828) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1153012775078117412) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 24740957888517) (lf 810734798640676894) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737953443865) (lf 76974940848136) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 9002947965552190685254) (lf 8389369933) (lf 8389369933)) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 524332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 680003) (lf 9003056017858387312648) (lf 680003) (lf 680003)) (lf 16443613413) (lf 3473791)) (node (node (lf 8117414155484147122316) (lf 15033172032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013001) (lf 8707800033984021921814) (lf 119311039013001) (lf 119311039013001)) (lf 2007157) (lf 16912449603))) (node (node (node (lf 13221601413) (lf 918820090991198236) (lf 13221601413) (lf 13221601413)) (node (lf 101716973625493) (lf 1130522264866586662) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 9002947947960004640806) (lf 6510288983) (lf 6510288983)) (lf 3391773)) (node (node (lf 10671480971) (lf 123155906297886) (lf 10671480971) (lf 10671480971)) (node (lf 1548459) (lf 108860778528776) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 9076843038133824847960) (lf 15101321431) (lf 15101321431)) (lf 3539285)) (node (node (lf 118209782145159) (lf 963870381587218478) (lf 118209782145159) (lf 118209782145159)) (node (lf 1026932878448541828) (lf 130851279847436) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040911047) (lf 963856087936163868)) (node (node (lf 1400995) (lf 1130481580922486792) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 17181229094) (lf 59928551661581) (lf 59928551661581)) (lf 974951) (lf 86871619387416))) (node (node (node (lf 9597689991) (lf 963856087936139292) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 1130522266879852612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 8707800052675719594040) (lf 123709622395033) (lf 123709622395033)) (lf 3326247)) (node (node (lf 12013707411) (lf 100059853537320) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 7674593206973476683784) (lf 8389140541) (lf 8389140541)) (lf 9445746397716005191888) (lf 3260771)) (node (node (lf 10330573028832560988180) (lf 100067638165556) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729259987013) (lf 135249460641806) (lf 57729259987013) (lf 57729259987013)) (lf 59930564993069) (lf 1335340)) (node (node (lf 127005875298439) (lf 16845471756) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750395977) (lf 17181474884) (lf 53331750395977) (lf 53331750395977)) (lf 7986815033) (lf 1134990677302935576))) (node (node (node (lf 79791760605869319544422404) (lf 900806791724859422) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515577) (lf 1130533263338471512) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 7969930296323065118788) (lf 2056413) (lf 2056413)) (lf 3359035)) (node (node (lf 99516071190661) (lf 1008918473160097832) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309023) (lf 1153029265873731592) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3424633)) (node (node (lf 972878684850651272) (lf 109963377180726) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874249) (lf 7674674278363839266836) (lf 57729796874249) (lf 57729796874249)) (lf 2105583) (lf 117653516083264)) (node (node (lf 10920940896786378440712) (lf 1130517865746268182) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 17181638744) (lf 14430134419) (lf 14430134419)) (lf 14020088509751603462204) (lf 8264961083723387158552))))))
set_option maxRecDepth 524288 in
private def p20377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfe190833e8c0717cc30146018be618021aac32306a910061938400839706ec0e541ab830e06aa0d8c187036106a60c381a88c0f17cc3034cdf85d6337a19dc32106750cde19083369a6301b46984dcd80d234b2692c3211a490486090801a9b2703746c94dcb8716347a6e4c53f1a3d371e1c78323085609ea6ccc5211b31197e341865e9b8b03746a3801b015e12b41d883d684cf099c16a4d639ac615426e1c0390736361269bc4b51a6d370631886e484db06f4136854503c507960de81e4815312b40544dbf881636f636986b98e1a1ae26ddccf3061936ce18d8db29a3301c468c4db9836a084c0ec41db836a076a6dbc26b055936362968d8c9a1f06f46874db58042056403f4db388360d22687c26b1a1d36c603583569b5f15142e646eb8c5a1bac2a84dad81b2053c08f4d9d82de3672383c53b06a70c8c03283528ddb1c1c3764dab802a030a6d4c1711b3b00d404746f58aea197c34186f49b2b146c6ca467f8e3219fc15c46dd9b3a1b726d3c34500f5367e20d8d9e89d713ac63943458c5a1a0c353831b0689367e18d81ef0a6e367c6d2c2571b2d0e46191853b07220d4a6d1c1bd1a1d36860b2808e867b0c8419e4d9f8d4a0d226cec0bd0c5e1a826cdc55509e61732318c7050c613666190803f1b31159e2ab85669b23036408f46a59b221a926ccc3cf06751b762998c7283cf1c1c36e84ec810706f40f34081810200040414d958642010c6ca4d97836a14dc0ed4d318a7a34c26cac3990679336e003801319b5364e12181069b231b3c32e4d8f89060f426c6c62d0d061a9c639443989fe16c221bc437090210e268ec0711a39362e2cd85250a0936262928d549b0f0c8466d462b8d9e18aa6c2c16b00c2023a13dc54300ca0d5213cc279058a09ea6c1c5190aa935260d98d488cb7196c317c6f90c5d0d3e191834e8c6b1bcc31a425380d60d4a127c253057a093a6c0c4bf09c1343e0388d0e9aff04ac2618434922735f44b382e9122535f616f82d905b624625e3cd7d16da05645e34d7d82ae05745b94d7b9af635f45d481f5179135f60fc81fb174935ee5628abb03ee2ada6bcc1bb007a072a6bbc2f9096e34fa2dcc2a505421fc22dac5b909e616d2054c015015233826bac4a707e635ce30784e48ccf1c44160c6f70ccd074e29481d2835f0b0415d84c1035d1a7606e8142868f0c6c2a886e50e0a1a741a346eb8d061baa0e3c1b3005208240e34d7181ba041a2eac5f30c2117462e884f90ba9038e0c380e3091913a619084a5067d139e274847909cd35be130871d0cf71c0433d4d6d8642149419f419d830a06726b5c4c109c1357e0288d5e998314dc639c31b068d31a663985e50bc631a2639cc730bd233026b4c31b00ba0d22632c5db0bb231926b3c0430205359632b86268ca3194438386289ac7195c3724d619a9e1ac26afc31b068e01f46aec69d0e0a189a38bc7170e321ada6adc37f06ca27324fbca55045227da6acc40b1aaf1c3c35dc7010d753556190839b00720cf22cec5050bea16742464d53800a193c38286129aa30bdc18746ff8e1e17b430fc61f0dfd0cc618c833086870c6c1a14d4f8e0a1a7212cc25911c135360d981c69a970c64286837106613526114850f005a07226a3c0dd020533761848cdc9a7f34fc2644d4583060bfc08a81a499670bdc6594d4385d2158c2fe4d41899634fe1898d3d8daa1b5c34641ad830e06b269dc4910896131a302c1810992101c0c8410b89561812082c1050016042a69cc1bb006e149c12081d08c33010c19c4617800a186430b4d37899618363068d358c861b4231cc7010c7134ce28d83369a6306f413581e69a5f143c0e34d2d837a14f40f24d2b843a09d2694c043020d32ce16f831298b732cc62d8c5d0bba3182659ccb3195e178465d4cb38bd2177c6594d2787123482378c7050de13496294804506751a6636786989a471c1c3284d218a76347a2e9c42b0ba5062e00d80978316025a1a8c32306a1347e19183529a3b0c8c68e4d1b802a051a323cd1b0c8d34762a38352828303740a043e987d2138268dc7190da10d5e19183569a330c8c2a383568ddf1be43774d17894e12a44354d15894a0f4a689c4a705de34462f986048d2b1c1c34a4d0f8a8e079a686c63f0da5198e38686629a171c2c36946c18d821c6438446c58dae1b12361c61f0d8519f636286d70cf9340e0c28d029a1319d438086409a0f04ac0be4d03895e340a682c6950e0e1b9a681c2f1033934062d382e50bf533fe27785ce862f0c5c3894cfd8c861c2267dc70b19eb0b8c67a4cf9862218843064cf78bb2175c5fb46258c4a19dc1304cf58946169c2fd4cf38d0e18fe386863e99e33394187492785be0b6c49340e381c606b2677c6870ce71c343394ced864a0c9c2464ceb843208ca674c44107f6103a673c18109460642672c70b0d0d338e17680fd033533860ce819905da041a66fc4a30bf533760c381290359336e292833c8caf1c1432b46db8e461a3e18786238c461a3a30ac6150db613b2335c6f70cd5336625e860c8cd31c643344cd781ba006a66ac187035d1c2e386870a99a71a14668c7190c8d333e390864b8dae192a321c7190e2d188638b87190d090c5e3108642833706140cd4315862e0ac418a4ccd8302125c16e8190899f060c25b82f90349133626784690999) (ReplayFast.packedGroup 6 0x1412768c4b51d0234d4264413d8612130c09e81ac9d9f13e427785b69d9b0eac1d1853b06ad3b2e184812903513b26261812b03553b1e261812b03593b16184813903513b0e0cf8e0b07a93b06243848308693afe0d38ebd8c8e132275ac2f10c0534462578d109d6312bc7584c29895e0bc430185890c0d2b5656a8c2903e6306a473cea311cd3a862578eb4876f11d41db840c9c9b0bb47504d43892639346a14e79897639e272ac60b1c760a5c72a4ebb8b823a5275cc70b1c813ade2548ce29d6b03f47584eb3815e340a758c2f103353abe310860a9d5b02bc0cc4eab897e116c2704ea98a8a078a753c4951a013a9603481e09d1f3a3c3874cd9860e3362751c2e1038a0a6c11a4ea181fa065a74cc523039d38ce1738e330b56191438a8e989d3f1bfc66f45ed8bda38ec3054e9d80da0782335c66b03ae085274dc203041d3a662b1849f0bfd34461788d109d2f127c6a14e9587f611042124e93897e1392748c46f081d3a3e35d840e9d1b0bec1874e5b8972396a745c5c11d130bec3054e878e2a3902742c6c508493a0e3218e81896a38d273fc5c30bd939f606480968e2f0fec22085c1081e1c5c3054e7b8976190c73cc3071cb539de1f784a509c139d624183d69ce70f4c738c521067939be2dd810d04f139b616f8cf10bf539ae25e8e349c5f126c2f68e2f0bf5397e2d28e5e9cd30c3c733cce50bf9399636d8e349cb30b9472c46bf8c8a1afa731c6230e0539863078e509cbf1c2c2fd4e5d99e2392a72dc5c10c15396611986750e1e17ea72bc0fd049939562d485ec9ca7075c12f4e5187f2139a4c0c5c10b862602727cda507ad393638986bd098d392e24d8d009c93130466e4ccf860e182c66781a69c8f150c1a74e4581da0642721c49b0b4a17ea720c5a519bd38fe67e85fa9c7b17b471dc61f0e3938e635d840a9c6f172430541198b8604641304e358602170c3054e3385c2126405180f3032938c629e81e29c5f187c38746c58d8a1c82716c54306a538ae29381cc9c531c3c713c61f0be12e6e1d9848c8c6f18fc31b470180861c0256ec04103952ace28e81cc956312a40ce405d80de0d4202ccb9b00b2017402d8ab080b32e6c56e805915652e6e026804f00a22e6a712c04f06d614dc03f8d5d06911a760b2869c9c471474710c037039d335e0338cd69b57019c6d581469c3f00f40e74e0f8a52383a704c0411c11091e0208527048e074270ec03f0671386e2948045067d386634383109c2f06fc16a4e15804a01fa27fc4ff09e216da709c01f009601f2708c24103a1383e022833c9c1b1bac03e43c5878a0f24214c429084e1232670c21319c10d1e29583469c17010c6c34e098a3a381e11f81d09c0b01c46934e038a2e0cc2697c5171a5d2386299801f1abd095e12b88e09c0301c40f24d658a6a013c109807d1aca07626ffc06d1a5937f60f284ef039d37ee11d81ca9bf3018c0474df78a4e07426fac479086937ce2778d1e824b04940724df180c205a40474def8a3a073a240c48109c137b629481ce9bd700dc0e54db59a460a140e4439180ca0e426d9c0fd05da3536256819a99c314bc0f981d8844b18a43138d230cae07246a681d903b60b84112820305fa0ae433c826087b7013c0f98db487ab0f5423e83da8d673384382411d81b2053408e46b180b636ca275c02b07760f8c35986b10d2a353c2754de981ba34a26f3c21d049137962a281e49bc717044074de18772352a6efc4a70c01377631f8ccc9bb70afc0ce4dd9894a0f42382c02b0e09375e15d827c9bab120c2724dd38a7215526e8c21f01c9366e29c8d9a9b9f254408d893c844308840724da5890613826cfc0630a81193635a869688ef193423b418b835612040c54d8b898206aa6b0c06506a1062e0d481ab058a0b1c24180e5031528ce1d88096946328c4519848c9a5f0eec19844eb89d60cc2670cd050e3131962968c728e3314342a843e59ac20f92386ccc10d4b1a9469947058776352a380c52106751be6052801a8def0c2437ac4c119a91bce25482ed0339196e2548198817b02f432d81d88a8315040f246e38aae1bd2370c54706a91b7e29d83548c0b125c30246d7830a338236ac05d1b3d1b3e1908d8a8d9b01746d246cb8bae3192348c1b31a5d06460c08190834f060c0d341c9836607220c9c181032506560c08194831f06040c741a5830606920d1c183034507760da81dc86930c6c1a441d9836a0762326c6910c99191634886448d7b1b5c36a46838dae1af231dc6d70c75086e341821a8c5b1a0c316461d8d9e1872357c6f70d5d198637b86608ceb1c0433a466d8e1a19b215cc70d05711aae38686aa8cdf1c6433746778e3219da30dc6f30c351ad637c86b48c271c1430944ed8dc613b2364c6e109d91b1e36f84ec88ef1b3423b46818d9611da337c6c708ed19b6364847685731a0415c421b8cde086a30dc66d0435001630d80048c27184c002461d8c3a00126cbc53f069d35262548d6a9a6701746cb427b864609ea129c32304a5074e0dd81d2838f144c0e34cc180ba3302085c5f30215345e0fb8d488c330c8430c4205864234ca0c4c4a51a2d03960c480e4837f06fc10241e3837a078a1d9c3250765065e0c28196833306140cc419f830a067a0e8c1bb03a107360dd81cc839f06ec0e741e1837a078219cc3210671)) (q (ReplayFast.packedGroup 6 0x3927c5c4430fb53d3e7c58f4e9f83242c174894a9e5700347954cf39db633cc7c846db85f61b6c72d4fbf8a0613d42db4d098b5234227c2c2191f093ed60f282789ecf149c2d940b1895a03ec0584f658db638da672cce51aa1172608d85c89eb307b45874e3585b208ca058c0b1033108463218f59042119ee16c831288e7190c7da84731c6916762a1859c8c933d94324867b1ecd3e1610182e105713d9e2e1821905063d9a113c3071f0a396a106c6630572089c1064cfb85c633ea7dec5250b6d34261718d091f5139ae3108e6a99f30bec67c4fbb9d8e17427dcc2d91add3ede16e83129f6b08647da4e45852a36ec7224d0981e634227dac5c304213eb67d686849adf0bec6b74fb38ad618027d8c6851f5f190c72d4f158a7614120afc15f0c8133ee67d86871adf0a5c18845c9860217246b78e368a8b3b2c09485451e293eb66688ef899eb33d47d5ccfd1cb53ea6171849d01e60642684cd0904652ec65d88bc89f4f00f401d8248931f170c4c74f839f061a127d2c6431d113e8e16d820e9f43351c55c4f9f897a0c1c0d24ef9860e3be27cec98b133e0a244084f9b957200dc1244ae983e22ba27ccc2f506193e5e28e8519049d2ae61248f8b039d04e609c81330035096e18084bd1e22096c0d24ab7958a2ae40f68ab69ef73dec75a4f958b3633fc2d846c58d8a10827c9c6211f230b6c1894f8f8c92057e31c815e9f1b3e2c70f82489f170924293824c9e6f0c2413a46679e6e32ca2ffc2e9041e199c2ff4f8985d2390a5aecb5d05a93e1e255856b0c0d3e16390864b1e313e0e3218f109f0318fc3438f7f85f60c4a108c2fd0c8619dc108867e9d0f0c4c6798f7695c703bc3224adb9d0e082a212c5c507f6110408d84248a8b151413b4acd95b62b340fb8ae29ee73dcc6f282769efb11bc35c840e9ef7090c75846378c6e058a7bbc49d1eed3de624e82dd1eef03bc0c84bb183da2ec2743c1c31d0d1f363e688ef054a201a673c2eb19cd263e2e0898e9eeb0d7c5804f73843a09ca18bc2eb09460c5a7b8c1ad00ce33522a2c54500d20792743c0e7049119161758ce70c8a3a1a7b7c3051cb53db661b8ae903ea307a7b5c1f717452d5e034806d16ad3da603081449e373c6c38a4f67822a098212fc2df05f6097a7b2c4bd1a893d8e24f83bd0bf93aa67548da303c201b421b4f619e4221ca09dc13b03553d7e10f80dd04913d7616f85fa9eb717545154f5988e6182a304c2dd05b620da108c2110c113d5e16e849d03253d562ae820e821715ac0854f539e6e0c427a8c16d035939d61508314976707045d94c4d877e313218bc5fd062e3b72334c4791ce904860938120856f0b7c12fcf370625085633b866903ae0a1c10a4211856e084412f4e5389460bac72981909c5f16942298e2e9ca70c5c66f42159ca60adc10a4f4f8b6209327a6c0f90202006a7a5ccf306253d261898cd3034d1f3615082a30f993d1e17b82f911353d164c5828712093d0e07b801a9e8316946084f3f8496093479ec041039d18ee31d868c9767087c00d4b5d875e0ec40df4b5b97de2e9c0f68bb296b32d6c5ac81ed16b93cee01f83aa9e730be417a88a49bdf00f46f74f3185ee3cc279bc6871e6b1c2c7894f3399e60c52798c2f512813cbe7768d449e5b00fc19f4f2b802a0512794c06303c13c8e1518bce9e37188c1894f078c463c6a2d1c5a303cd3bd6176819a9d8712b476144eb86b613aa05ec055017911b62978ef4876f11b41db46dd80ae1b721a3c365068d1ace1b886b28153002405445158a2a3c1a781c0511e05333e25e8cce9caf0bb472b4e4585c639121edc38107b533860278ce09a5f00a4697421b8372086a30dc1b90c353b6e1738eda9e2312f47914e37860238da76ec2eb1e21380e0188e0298d3149c76e469d80c21a72633cc690bae177c2ee8c668e0f14943834ded808a37b275ac4af1d691b8603886e083a701140e94435860e334432184bd1e4606942dd810d08693b6e2508eda9e4f12841888cf31db53c9638a862319653c8e183860a9c6f12e471b4f2189720bec2e08eaf1e353c7e25a84c89e3b12cc24b84c89e370a8c18a4f198976045c0d24f17899234d669a860a9d0b3a143054f1582520c241394f1385be390a788c4a303253c3e0218e709e1b12b40ce4265806e3a62131c265056a098a383c043067d0e761ce87069e17018406e816502893c2621585d09e0f08bc0e44ee78a423b9a6b1cd6303b1284e5038a1306ba282a782c50d06613b961c28ee49c2300f474c4dcf8186035a0bdc13102f5225e1098dcf112d345e2938e108ca3194468b4ee98a4a3ba2781c36118e53c060fd815101013bfe0f5807c9dfb14d41b881ed0d653bee13581e0817b084c29a80bc9df312f40d34ef7800e030a326c64d06613bd628481f30aa13bce03480c29de3125c6bb4eef89460bac2fe4eed99a60c42775c2c10d1523861b388e08dab0dac36a4e2582a6106c7124ee987260cda773c39307960cda1a4c05106913b9629083cb06752536109894c9dc713dc2b64ee19dc2071a6e4c38d1b913b8632a862b01013afe25b8ebe9b23105c12a804d0296364276fc2f9062138062a38e009dbb09040e64edb8146064a76cc4971c893b5e681803b1d613b5609a813b00353b4e25a8181092e19b22d7c321064a0f422d6c5ad0b5e) (q (ReplayFast.packedGroup 6 0x285a126c5d713b506c60ee80cb141a0db44e140d19ab6273c1b68a6c81970b2c065805f090a01840d8806303ba0d64167848901aa09346f680d10a3a374c2be827d0876177c1ad89e9147a27fc44b8a788bbf0b2c24281b11476279c4fe889714c9034680980d0849b03540ee8e210a3a14a48098a7083a3164450b40cb806e07741ac808f01960c8427a84fb03a203541ac82c3059e177c809824d1b060b4653880d194c20d6c53b40cb86b200dc04782d109160b0c16789c1019603445278a5503a5034624582d106b200dc4e080cb011e077416182cf0bbe36a40ba80d11f1a072a068c48b05a239f44e040cb81a2032c04b49c1806e0d6416784890376006c53389c0949f07746f685de938307741ac848b08fe099406a80cf07ae34942efc5df138229bc1ad8a7493830dbc1ae8a6c8bbf296c52e836314bd07761ac82d1091611fc167848903760c8c0ee85df138200dc0328a4f04ca035406780c907ae025c692801b14ae299e6c28da901c929566c4824c949f3c5452745df83ba3c542ef8a4f9bda29822efc1dd06fe0e04526900b149e177c2eb8a55048229ec2c98a9a949f121419181bb08fe17dc24582d30a52167453e8593153929362fa8a5f13ba403c53449dd8bbe175c526824114cd27060ee901b1395077680e837903ba0dc471089cf0b262772126cda902ea09320eed01d06e20dd41bc832906b2149c0ee89cf14ae29ec01b8065011e05d42f28a4e83bb149c29184ef0a1a0c641298df3009201bc03880651382271c4e889d513b226fc297858113ae155c10981dd205a276a0eec1b50b320974276865f03b9407678a8359203a274c0328df31e2a407471089d29e2b06ec28e8f148ba717d42a185d2a05701340a88e149b5f287c2f28a0495a70eac68f4a49804a3782376c5f70bea0c8c56945a38dda168c2b24a47885e17d46d74a3fa05628fc1208a47205a175c524502d8bea403a815c3230bee122c169848508fe06ec2ee8a490b3a149c2f18a46a05309044ec500f8a8610ac2e64f678bae302a6b4c37914b9185e2fb900e8223044430b42418bea17cc1208f668d4b1a946b44f158bee17d41918f14a04f03740b38144a04b17dc24582d3090a11fc5348a5b06461672811c5f50be616c252ac5f30bae3f1452a5021803e01f280fc3bf066140761b98a770b262a4280dc3591c1d38561bc8e14927f170449f4a9994d60d844ee47738b821dca52bd01b14be0dc453a464d8c9a295c2f28a988c9b177c326501b86ea0dec52e50198bbe293a80bc5df14994056216805ca027404c1b2837114b5404e536835f14b9404627085d4a01f14fc2bb500d89de1732805c5f70bea06ec19085290a0919362eb8a5487cf0ee4288864d07cd00061ad83b90a2231cc00083309ac714bc6b15009956e07e40f98ba282bf03bc0af8f76a00f0bec24a90069edb11342488f1e8c0b1a1c346863f0e161af43028cde9b430a2c7cc4cb580c200d46d04b1b963632d45854ad99eda07bc0f48ad8991332246518c7d06de32a265acc7d06ee32a258dccb516360d846464cb586ba0dac57f4c89991232341ad8cb499130d041b18c889eff02bc1ea4eff80463bfa6b4c5371ad13226644835d19453d2e7a58ccc9d5f0bec25c8eaf1efd34d625a8d349f5b3eb418a500785be3c7c77186d30db21c2c3118f5d0bb60c42802c281061d14ee29d834e9adf133469e8d6ea0070b6414b86daa00312cc22184c89d1f392c2d58e8e9fff0c14771442589761092054c1850151248e16e89228a2b00b428a4ed985c63b627fec023174d089601682248e2f12e438b4e5585f6395249dc30112753fce16e8ff28c1b12d430684c89ff710b47f84ff995f20dc458c4f8b88aa3e2a7fbc2e90bf5064e173819292470b9c4914ff5801a001c0594ff39b76064a092c0f702491d162d287449e330be478c4ff180de0d52569c5470a090f3e1e78ad2987b07e40f58c3c9fdf0bec70c4fd595f23f5458c4d359a6a132a7f6c4b51d113fae1628cd49fd30b1415d824a9fcf12d417d8d409fcb13347f1cd3d06293f861df8b389fbf12bc303492385d6248a7eec37918fd3f6e7a6819a9fb30c9c28184fb0b9e10ea7ebc2dd03253f4e7e98c8b06c232927eac35f16053f4e1b6837918ed3dfe16f8f7e8adb148c2b6412587fe04927e8cd25066e1864292824e8873147c21c856c9e7f3cfc27c85b08a33146428e824a9d7b3af419c4fcf8086093a7a1c6211d113cb617d8f1a8d071a0c34648558b862152793c2e71e4d3c5e17785ad0c0d3b8e25a8f169d7b0bb4080803f032d313625583d0988312b41e8421f815a006a092c21f024930d62778ee2984f0be41894c21859a0afc7cd4bb197622e9260ccc4d18bd305e01d8f42982b3264657836d16192b86290833695a714847964251858a0aec128483985ba0b6c16f8838817b02440f680bc959f12dc75e81a4959b2b4c5708acf03da07e45664ae195a607ec0f88acc959f2b3c0f98c1495a72b4c57081e903ea2b32570cc3503d62bb2569cc21183207bc5694ad1984e2b440f681f915c12b4656881f3182d309e6138b1903d631027e6c58307493f2e10f80f701c93f26095845d08653f1e24a849313353f1627c84ef0b613c6e16f8f1b1eb93c360578f0c99e33c4c16f8cf08c8f1c2c74b41a78996191c0d34fc388f6) (ReplayFast.packedGroup 6 0x16645fa44038a0617e427a85b10a4e100c2d28bfa899b0c5c3c384a3099a149c26886d2899b133426584b1096e12cc19183270e9a1e5c22a8fc90e5d149e18b84190f3a149c22684cc8833167420c832109aa136c5048a0719d916761908bd2883b13ec28185cc862f0c5c20e459989b2134c676441d8bf213d428185b1083915be32086bb0819107619085a517b50c5e18b878709a21b4c37e841d0b322b8c2b7845d0e5d15be2d28599087a0f742518323064216742b787a3074a15242e085ea8b3b1444264441d8b320f7422f841d15c61caa2ccc3dd06460c841d085030bf213d42d883210b4a1664201858f198516662c78c948adf2b8c0468732883b129420e456d877a2f62293ceb90da5144625987968a0b113426444eb85d618fc3858f631db90c5e1dd83b9062d134631f870b19ce102466f446d89ba28a426e84d109ae28ac676441d864a0c842d783d30aba026418b440388061014729441986422f7a134c32306420df41b58c74806700cc79d426784d2099a1f1c82101de1f121ecc0631b390f46025837f00f90cc6287855085a739247dd402b8a2200aa0e8c1d117ee2fb41b28be284bb09745c7841d17d1097620d8419172d09061208b6f08062de2120c407080a2f6a0eec0d91aa507460e88bef06d22f820e8c37b06c62f92065cded0195072e242847f2021032e06581bb03a20f741e881dd00e6277478a81cb0482151c03886ed0a0e149c2a08d1d06ae0eac215843d04ba29341dc8a4907c61a5a12eca61151a2a2c5478319004a0ee419885570a62166434c87890d91093622a90068483072c4ee8f1503ba01cc0e883dd07a2032c1268a611482009428883b9036a013c19886930d3618b403e81ef14a2090454683d915160b4c29a825c87b315fc54842d393d629044a68a8a84bb2984288831907ba01ac30b8a8b0aae18542cc8a8f0a8640b4569424d839607740e880cb0bee093451d81f308da1b9432b825d077a278470f80c709de279c67089fe84bb277478a81dd00e607441ee83d1019623c41d5843d149909360e881cb13ba07740658a490d2a1b9c236824d03f628fc51c424d819607740e581d114921a54373846d0e3214ac525857f1489072e4ee8f15064607442fb85f5037609341698a6315120eec4f1803d04ba2a4c29f85050a4e2a540e584090bca27d411f8a5284bb0b4c4ee8f15151206ec12e8a430dda149c54a85e314fe01c42a3835708563d9a12ec2d303a2093453183bb13c6277478a8a8903ba009406581f31aca031c4f6424d83a20f741e8824d0ada298a126c9dd1e2a07441ee83d10ade0774012807313ba3c540e883dd049a0eac6a586930cae0b4c12e89dd03ba0f64521852f009e076c12a85c30ba6302a1ecc9dd03761bb429389c084bb27740ee81d107ba0f440fd856d14a609044e0424d93ba3c540ee81d107ba0f4406588f10ada2a240f98d1d1485077612681dd1e2a388c4e6424d83ba28340e883dd07a209342d0825d0ada2752169c1d107ba13aa12ec1dd0376171c12e81d107ba0f441ec82d30bc615b454a42d3864617dc24582d3090a11fc0dd8a7f1506148c2eb859d1509097601b81d107ba0f4406582cb059e0e3c6e38705120236146d183bb13f625f4501825d1449240650c8e1113bd168612681d107ba0f442b7c56d15110936126856f142e2824032803705960b3c0dd85a11b461bb429387050a82279454b470580ca0e3c6e3808f1b0a05d413b45a1943607441dc8a03037617d42fb83230a7e141429381d107ba0f44065848508fe17cc2d081f111e224041c7857f09be23fc2d2844d150516860dd85f50bee0c8c29f85050a4e019401b85a1071e023c0ba8a048b4316842bf8a868b43178c2bf8a9a8adf093419185f70bea06ec4e989d70a7e1414293835393b2175c2f189db205a2742126c1d10aae0d4c4e989cb0a1214ac1dc824d137a1acc38286930d2e1bbc2b2856f1c02271a2b7c9cb063206d40f8861513921684814424d83a2272c1dc83dd07a2387c06384ef0a4e26fc4ec85e313a209341ab8071129a271a126c42b04990d4e71084ef06a607441ee856f0aba121423f85f3071e1654270861093cb178c54049dd83ba28324e0ca950bae40b460545c794c6148c4ee90248a6729ec2eb85e314fa40b453a41dd83ba07460e88a1083bb07742bf8a2a89d70f442b643fd80ae13aa0eeca1b03a20f442b681d107a228240ee8a0903a20f441a080cb14320ee44d28789074210f41fe86a107c71ad41f143fd8aae1444299831b000231cc1a1869300b612e437886150aea171c1fe83051d09077628e80cb0bee17d40dd89e507720eec0ee8e11138127964d2878d13c915b62fb85f30ad927fe2bb8a6493fb015c63249e99bc234144f449f98b82240a4f4c52d0e3127962a98504805700ac80f49c18b0627920eece1f13c507460e889c103ba164c4f448979a9e225a4f4c5e514b127061ec8a1e912f14b478145df80a200840ab807e83bb164c12081dd047e2b721ecc5272045077654d8a6b081227e2020c0411c0d06c66a78f0281970d6406581b107b234940ee85df0b1a2a622efc5df06ce0d8452e45df939e0d6c4e541dd81960d641ec8d2503ba06c44e68a5b06e629b42c68a7287b337b40d883d1091611fc2c58def07b10f46245847f07a638441e841b18362)))) (q (q (ReplayFast.packedGroup 6 0x1e0c479858909ea13ec4e289d5137e143c2ab89fd0d3e079c2de826d13b513ee06581f9140113d60658a3503f2275a244c0cb0916121423f8489139a28c40fc88f2899b033c20fca2b091611fc2f989ad1322162449382fb07ae249418789a50c8e1a1a1f1c3e31a3a0b4680982d087c7162468e83e3099a033c01c841e899b034453b89d306ce29c220fc48b08fe0f5c06b833b00c613bc0f243e389161214165847f018e01a41eb81e503c213bc135833b035a002406143278a5a0cc213ac58f14550966469828b11a9038e16582cf0b7609d412c40e181c2038c15d819a843f024436e40a78026029c10f4325802602ac37c4323971a2aec0a58b6c86430c843e382970f890c8614e82a311a9074607883e2802707443ce844d09ea1df417d81d10f3a004c0868491159d004e1908013083e0c9419383230b7613344108ce286431df40e8879d09220bec19086ed0e7a118616e8d3e883f1df417d81d10f3a107c77143258ed211840e8879d0efa0b6414b8d6f13ba0c9227ac3210e990c96192873c89ab110c771446188c2133619081d10f3a1bb43be8797099a18847454461802607443ce877d06421bb422e84611d121c8c31184cd8efa39d43ac4461864207443ce86ed0efa004c19185bb086e04c423085270da23db2230c3210b861d1a20fc1d109221e720e8c1d10999106616e8da086430c843b6879d0922004c35f844d1e3e1b4432185110efa1064745874088331e74248877d05f6113478f86d90c463eda190c3210eda1e741918419089a2f8a20cc0130d7e1e5c3b6879d0642004c35f85110efa124421f84c90da2190c71b8e890ede107c0948b9086431db400986bf08c2004c20c8eb102e20bc42578ea106460c847df8eb50c0e161c7e6441980261db435f801309f613d428185cd0c2216c46098c110ee6160c10e82a71cad0c5e2e08e5483a3074400942698d761ab20e8c45f04d1004e397879d03a21e1c397879d062e06141348459083217cc26a859900250c5e397879d04d210f44788459062e13543a248f18f0e23c4397c77d1eda1cbc4f0cf070db1277e22a82a313bb125c78f8d3d13911e366ee86d2864b0f74192878c93b30b644ec452799a2190c26785271d11276614a831093a30b7c6bb49c985ba3a323b6c4d508311d163b6873c8033163c1d240138032004c0a18b990e8a1d324e3cbbd181a084c5af49c1889a3b424dec2e71eed25f62268d428b5f16bc5d7494d86ca0dfc57a490199fa3a5a478c1d10f391e363c683df0f0d208623c843a8c830eec1dc8b3c864b0c9419086408edb1e5c397874d0efa0a8c08b876c8b0716942c147a385ee0c4a3d0cbd31fc22fc23b9c5c30ee5190625686408f133c646698ede8edb0b740af46379eee03bc31b47458f2e045c397473388c62ffa395cd3d06211c162b58d108ddb12dc3a646bf8646130c095813d1fb11a6e24e86998b5233a2347c1910c7e3fba207cfa90d7e103a324c2970b4e0b7c6808e590e2a0ad43474641815e0f4a316c24116e5067e178819e8c2f12b475646158b4a39b2172c2e51cb917de17d8ee28b8f04c421945af959607ac5df4527821a16ec21b42698a4e0fcc13485a18b1e139a2c6c2a10db5135625385f3064a0c9c0c384d484d309a43c3832306420fcc1d0441988321e82293c2690f0d11b625f843285ff0bfc32442698b1a11b42d082690b1e149a2d0c46d06de0dd41ae858d0646163c2c98c9a8b1b09a42c6459d898212a4271458d86460c84644452786460c842938c7906f631d2293c36906c6320226fc4a7097e137a26ac4c1091909a606a826888db09a4191832108da135463b8ca501aa0dc464c44d581aa135463f835f195d13561b2835b191511b61ac84fb09ea155220ecdbd081909a61908323083a09a4236858d163511b67e9836b07020ddc63c441d84d211b42c6852706460c8426a835d06d22bea134c2690839160e2d4876c8a4f0c8c1908fd489ab2bd41ba8b0488db0c8c1908b1a883b0c8c190841d15f22c0c1ad8b0c883b0c8c190841d06ce0dcc63b441d86460c8463f836119310c5e3d083170e79106620c85f909ea140c2d88f4088330c5c2fc841909aa149c1928321064e11b439e84a9091a12fc20e87970b822f72236c1d10b0611b43c383230642163c1d04583864a0c843c3873d0b0615741dc8c410f19160e191832506420c9c39e84a9091a134c25f83a1083a1e5c2c185c11815149e2fc84f50a0616c42d28a1e89ab0fcc266c1d10f0d10660c284f50a061d142d88a1c83a30c8c1908419099a07445098a0b06b611b2266c323141a0d7c1ad85a1142d07462668419064a0c9c26a81d109a6136424641d1864616742d081d089ab0c9419384d509b61232266c41906462fac266835d08da2ffa20cc41906460c845048bdf17a2281c1b1859917a90c5e2d7832106462f4418b85270b422f5c1b68abd01aa2f4a2d7c3170a4e16842d7835f06c22b1406a8bee8b5f0c5c29385a106462f845f2837901aa2afa2d0c58f0b222fd22cec36f06b62f8a293c3170a4e163c266452786460c842938bd106ca2f5a293c35b06e22f92266c32306422f7c1ad8bea84d309a41918321099913461bc8f74899b133457a836315ed13361b7835d160109a61bb8268880706dc0dc82b8862f13343ce8317080611b62368a0f1422) (q (ReplayFast.packedGroup 6 0x2fcc1e38b5e817b275405e8bac836334745de40bd8732301c1c581b10192033c68e853f16be2d045de80bd1819276e1cc8c0706f6275e06a8bf293ab0e646038bfd139634e4378c5e3181d0e161c28252864f0db419346b59a3a2fa22d1c3671abd087e5af839d17d215f46068bf306c6033c5a0821f138e018c696407b809601ec3138d4f198234b45de457596be012c0388be904ba0dac6d344d580e637bc2c880d68733163c60943438b222fca033c0c9159207ac011851b000e019c0358b9717d238945fe83990679091628a8c0e846f3624017c5e5181d000e00185a5181e31a47158245046e2f347cd81fb1591000e1238add181e08fc2f28bcc80030ee42ab852b06e2143418c834300023784701869f000600bc5d685a316f60f861238c0e8687155c34986971a9e1bc437786b5068615d42b283e1060a125426a49d3979a07dc5d680370bca303c1238df7048a08dc7cd49cf8bd22ff21d0cbfd0bd2178c6098bcd181e34e45d681ed177a38042a48593074127362c98c12939717a45e6401380262dea4e2c00706a1270e1788fde8a0706ac0d484790a05051600580070289173676c8d0d0b99133e14b872a829f0b74342868719a218fc267814f032126fe2b583f11efd085617e821492d312d4745469b81e61a6a493c1fb2055159e284856689a30dc426843c786ca27f20d1c4bd03450b461e382d0841b0b8410642cf85da0b3a08cc29102311cae39584c88423170c108492585161b6a47bc281043238d2479c2090ebd1d4e0de81bb16622ccc5958b3b167e084c0f6875291e30b747a548218b0a163c68847c79e860c32200c40117351f165e984d117dd1e760b682ac8f2f06f40dd8bbb175607b4601478785ba12840c847839d061a123bec44d200d1dce1f786f88edf13040d6476d8b823aba3b4c3f31ad51d8e22c84e68eb312547ae474d896e1d1a293c2dd0a4d1d1e226842e8e8b1c2c7534741896e115439ec4950991057e229815e8e5f11a47d24721889e10ba0cfc4af033d070618880179cc617ba008c1bd0022005c0e081431e6e051237cc4a51c9d1bb68048ab7176e07ac5d446dd8dba1bb45c4837317051bb61b0836717091b765558aa906b62ab235fc2b91c311ab61718e448d1f084c3b145b38b660c520a8c151156a2e740ab8b6a82a31a3c556815116fd1a3e0a6814b15d5197677681a48beb003400385f48cb30f0c23a840c8c9b0bdc679464b822e111456746478ac616c231dc40d01ce3bd2303c5a90e2d17d62608121018206aa2e9c4450991173e259842e8b9b111478e45b39a7a13222d8c2df1cce0c4a2d6c2dd0d1d058e0b1863b0621166666884ce8b0f0bec2c1c2d9094639122accf8f034914ce16e8e868a4f36ec7bb440f893a03cc207451f84d63ca2009c0930076004a288ccd50a070aec0ce44fb829611fa242c06b06a110be24884c887cb12941f784e487c7048c09680a685a700fc1e7833f0a4a181a168c559012a0eca009c01319ad0b3e0098fda8587004c78b427580262eca12bc013182d092e0098f4c8273004c09c412180260482117c0131da908b600985ac8317004c0c5422b8026371200dc013003508a6297804f03ea008c11481db04560a4403f422b8a1e36d43144229809e143c0fa80230cb21974691862b03920a7403f41cb86ca0f944fe41b180ca372a068c1b10c4d032e51581cb04ea08bc11480cb0b260342071c1671bd10346068901501a20b2c16782730ba6038c1f1822b14fa0dc4534422b84560dc480c422b87c6405a071c0d105960b3c13985d30c99034616780d10a920b446c4803905963614139864d0bea173c2778d548197032c0e58275045208b424282cb059e280c5028cd501c621fc3908307097a192c0d2810d04ad038e0e58275045208b406584850596280c5028cd501c63c4443f40cb839609d4114822d045e10f406585f3019223e411588f7092a280c4e18a01140a013c28780e31ffe358a115c1cb04ea08a411680b5045e12141658a03140a038c6678a2510fe0b4c0d6842f08c908a627d81cb045e08a40e5824b09f628ac13a822f0a0608ac1618a470c990b0e06582cf058609240bb89fb0fe6270c0a589ee8a07032c16782c3049234742a485f50be6164c2d983e30a3d092e27d8a2b039609d41178d1d0a92032c2fa82c30be60b3c28885030496382c2c985b10a3f147c6bd80cb141a28044e18a091422286401189e88a23018c6d44503839609d42f985b51b5d13ee51581cb04ea08bc68e854909f6164c06844fb85960b3c03184cd1b860354168422981960b0c16780631b5209244b48a05140208a44f744f589363a3a266cde504ee078223fc023009a01fa116c0cb08fe08b4517447f819607dc0f88a2c883f38b4219422f84ea072c50a85e9140908b60fb81ed147108ae065822b145e28dc11689f0845727dc115822f13e5095e139825684db013c77f41cb9456164c13a81cb04da032c5018a0103da23ca1a9c21300aa358a13ac275142d072e13a8a1704da09d451581cb083e0d4c1f1847f06fe0dc44e5447f9ad2273a1a9c0d106a60dfc299441f82ea122c23f80cf055a16241eb841f05a2122601c8338883f0b2c167902d1ac210b413e43e38bea17cc29285b084db28ac2bf8275142e28ac13a8d1d07c609fc06584cd09120c6c296841f018e) (ReplayFast.packedGroup 6 0x2ef429b8e09179a07bc6f7859116822fcc00f85a2805f00840168c071b2a2ff40118bad1c122f340178be90daa2ef4696806909a900be010802d180e36540118bad1c122ff45e683891c16179c6074023805a301c0178be9071238145de802300ce3482011cb5f005a301c1a18021005a301c0178be91c0a2ef40f580231b2a2ff41be8d650afa3032017c023004200b46038d9517fa0dac01781eb03ea2ef45e68dcd1a622d7c5cb81530aea01ea017c021005a301c6ca8bfd06d601441a08023005e2e5c12e8153068a01fa017c02f177a00840168c071b2a2ff41b580231a6201b45e6815d1b9a01ec5af402f804200b4603851b008600bc5f98395067900be01185370b4500b60108029005a1c1c607802f072602f2017c02d17e6012470d8bac805b00b45de8e0117d200a41ac80210666017c5f98049175a00bc020806900da2f345af8b97078e35747804049805a2ef47008be90a5a07e4024405f80520d640108393079a0f2c5fe8b411816017c5d681f91dc205240a98081172d017e1e483cd00520e4c199802d177a01cc0108043005e0104007806d02fa1b5c081402d8052017c1998071004200b40208bac805b00b431586e903e614bc01483590661017e0f9802900421c1c60785e317fa0e1c1c98e1b17d22fcc02f8bac805b00a41ac802d04da2eb2040c0dd00860f341e486d71a8d00b6038802d004101c6014835900422f341148bad0bca0f82017c021008600bc0fc8dfd175900be0178541181900be7008be90a5a00a41ac8021008600bc5fe85e9179a37f45d68efb172e054c3588d5d08fd00be028802907262fcc1a388e10a122d041e78c0a805300847058c0f0bca02045e68029159201c45de802f06da1ad2017c071177a06f401780211c16303c0218111036a186419e8e7109de13c423384a50b4a16a447c82c311ad06d60108e0b017a303a038c0211c16303c038811182e602f2038c0211c16303c03880bd8bc62ff2038c07100522b2401080431446289430c833d09de02f41b6837f17d22fcc1e28354817b00a4564804f0a5e008c01780211c16303c2858e0c80e30084021800f1a521864081823d1e19017e29780498046168a014c1b3005e008402183d91be236740b78bbd172e012402f806516be2fa418d80d5019e2fcc5a08365078e024401487c90d3e0444386402f804200bc5e6802d175a07e40f68ac907b22ef2016c529008100861cc8c07005a2f3405e8021005f07dc0404021805a2f341cc8c07005e02f40388be9005a2f340108399180e2dec6c48ac91c1e0db42ef8651175902f60388be9005a2f340108399180e2dec1ac839b159207ec0288d8d0bbd01c6010838700e202067078bac80e300840168bcd0732301c0388237159101c6022802d179a0e646038071177a02f4114407180420e1c68e404587320114603402d8732301c01680458a5a197c5f4402d805a37b45d6402d804206d45de808115920e64603850f03f201145a080710a8230340e3802d070e0e4c5f48bf300a20d1a0e3c399180e00840408ac903f22dec0ec837f0c662fcc69183cd0a2a3ba4607402d836a2ef40108081159201c42a08c0d0732301c0fc80451682366460585570a1e2dec01681b30eaa0cc43738d2303ce14540e48597181e088c7de40718732301c0fc8b7b005a0084038806d17d22e5c1b685a309f62fcc31483931a46336c122408180720e6c0ba8df8808b06d45de802116f601146078d891592020411284fb1c262e5c5ab8efa81030e646038b7b03b20dfc3198bf31a46071a022c1b5177a00841cc8c0716f614543278631010201140ecc35906da2fa46878da30dc236445cb408196f6145432a862b036606d45de81db159213ec0408b97029236da0dac1dd007e2d040da8ded175a0e6460381ed03b2076c564804f204208961cc8c070a1e1baa0eec1b51bda2eb41cc8c0703da07640ed8ac916f600b40108225181e149419e838707260772112c399180e07b42878b7b0a2a348c373855083bb2fcc2d18be883b72dec016802100720e6c6c480c902ea370c04780cf0eaa303c5af8b9700922d0428a809103b907666f68bad00420e6460380bd008b2b2401c8044817b0d641cc8c0703da0754010804f06da0dfc5f48bf3017a001c01f8dc91682071c327865703b203344e341c78042071c7738c0a817b3b9460580bd04122d041e68e1c817b3b946058399180e07b45bd802d03aa1a4432786530cae1bbc0ec8581181a271c2b38385076a13bc19d404586b205d404780d500ca2fcc1b28be880430e646038bfd08362f340228399180e09ac5f4841b179a197c5fe80bd15922dec0108a210a1e07e43518bbd009e0f6c11286290c4e0434691865702f207240ed822304aa0aaa351c26b1c022fa232fc52f0a562ef460680710a81106e1cc89cf180d09ae5fe8399180e272c1cc8c0716f62ff405e8ac904d601165d680451a2e1bc2135c27f00a214b41a0815907020084510850f03f201fc31486271a46353c0e483490d62088c12e8225177a09ac15440bd97fa0e646038b7b13aa2eb44ed80bd17d217a45e689e30d461a9c31a865f13ca106c5cb81691b6e0ab45de825503da34ca20dc05b083636b412a808d055927965fe8399180e178c607852500720cf24f1c399180e14b401c86b1172e37c41cb80c90a7f))) (q (ReplayFast.packedGroup 6 0x6d605782f1095e15ac7c389bf0cd20f5c76184871d820e1c21d41b185f60b7c8038495062217842f38e3f1fd903860c280e10919062e16d8fe682bb05146f84013802617d20abc01307c505060098324814f004c053413980260b3a090c0130585044600982568207004c12540c5802604e205ec013024102ee009822e8123004c11640818026062a03fc013045501f600986ce8037004c00d407b832e066415d8479035901c62558fb280d30fcc273406789523aaa028c5c50001013e260804d894e0fe46b9401380261d5a025c4551a7d004e025801300ce004c02680b50a0213f42bb80510d1e07b40348cc6809b004c038804d009d01c6009850109fa06ec0648b6103da15dc5b380698b1e01a2033c1bd177101460de81bb18362d843478c2c809f06f40dd8048809b163c027404b8b0a1624028404995aa012462181eb163901260fc81ed15c9004e3af80130096163c2bf81bd037601243a9879716b208243478ba28027033c009404b8a0213f40258577037630c402680cf11e62d52025c071019201ec067855d0376012c59680670ebd012e0de868f00961d7a03dc1bd0376307c3478b6280e306f40dd85ae80db0bb47864069837a332c5b4868f1891019e5b4820916c5018e3208b3480bf1e84320856c80af2b6461b8c2503d62bca028c1bd03762ebc60481ed177d013e0de81bb189230bc0f58b24809b06f40dd8c4b186207ac593404b84122d0a024c0c9002706f40dd8012808b169c78d401f8c86334425e801f034901062d28f1a805f0a8430a402d8b820002015c4a91ad6164c2ce4023897e3aac22d8022805338fc73c40238b26138a010c4950b61007e7378f1080271bb42c785ae802311646c0400384e209bc16a40018732301c00f8bdd00020de4564837113ad000600f8bdd0732301c0108ac900462fcc00086290d2a29240018c0a80030e6400f80210052008c1d583a517e62f7456480250002301c1e88b5f00d600440278bbd0a8e00aa008c3990052007c0108023074a0eac564802d179a2f746038927172e10b4012800117e60f445af807f204205240ab8b410022004a016c3990052007c0108023074a2f7456480250002015c01686e90c5601f2016c399003e01145ee80010e32301a011c399180e0084564801f17ba00940118be900a20004016807f029214b401483a70a1a15443728d4f0692105c0178462805b0e64603802317d2007c0108bdd1592225c31340238732301c32f8023019a2d7a011c029071a2ff41cc8c070002007c5ee85e3181e00b43158022805b008456480010732301c00f8bdd009610145bd8e131c2a2d040a4815d02a600ec5e68d93172d00ae0268357085a2e5a010c001003e2f741cc8c07139a2fcc01086b3005900861cc8c070a5e14ac0108bbc8007162460940018002302c001802b1591000e0018bbd0732301c5118a2503f607e45e68049175900ae0008c0b00062ef40148399180e007c5ee802b175a07dc5e683a1071e0e7c5f48bf3019e2d0469786931a9e319428f805b172d00ae000804080070e6460381f303da2b241328bac800300a400f8bdd0732301c0008bbd03e607b40f88ac9175a2f341d08d39071e0e7c0648c0f17d22fcc5af83fd168235e4204823f16f50006014801f17ba0e646038003175a07e456483a11b3e0e3c1cf8c0d17d200045f94003803e2f741cc8c070a1a017c2a08c0d0aae37f401e8b4100560efc34b86ef0006159202fc399180e288c512800d000e018c56481fb179a37ec0e784ef09e2078c0df82668093148c74c81cd0012001c11d81e509ee06fc13381e08053273460980291592007c5ee8399180e009402486951e0a2fcc1dd8b411bc2302c02f850d00ce303429585510dd218ac1e880c716bd017e1cc805f180d019e00f8bdd00522b2401280490d2a0e646038bf31bc215e4605405f83f238445d6404980522b241cc8c07003e2f7434f804903e6152c5de8d1d1e062fa202bc04f009a2ef46878b968093304c373801f17ba0e64603850d0aa214ac2bf8c0c805f1374609402980522fa400f8bdd019e032406a8b4116be0ff45f9402983620e646038029175a00dc01781f1179a34e4607804917d2019404781750179012600f8bdd00522eb41cc8c0704ca302c0678b4100561a4c6a780c901aa14fa017c029175a00bc020c265181500be1cc8c070a5e007c5ee850d0aa21b9c34a802b005b033c5a040298732301c297801f17ba07b401486e70e3100a61cc8c07003e2f74018869500520e6460381ed003e2f74286857b0b1630345f98efd06a62d040628b5e8053302c6f089d680471ba438c40219b3e303200fc0210046301c6ca8bfd003e2b2406480d5043d008e0118be9003e2b24010802906b200b45d6802f0d4218bc0208b5f00ae017c0308165019e2d0404880bb03421a740a0841704aa01245de81ed0d4901260118be9005201045af801f1592017c1cb8bf3005a2eb402b850f1b3e147c024405f803e2b24014839717e6008c5f4804116be0e6c5fe843704ba023440784550395012660689d3068d010600f80c9159100be00f8ac900520e5c5f9802317d20f1c0648b5e805b00841f08029003e2b241cd80bc8047007c564839d071600a4603401f805a301c0178b97003e2fa40378d26803f008c5d6802d180e00840178b971bfe) (q (ReplayFast.packedGroup 6 0x16a42d2896687a311ec6fa43cf843a09f21e6c2fb13b107ee0fd81da87970f4c78783d687930bec182893a839f03c40e743c788fa025a1e2c01507fe2e6a1dfc44d1e3d0e9e36c86230cf50e866e08718873f3a044bb439d852a0e6e227872a87330f7c69d439786960e8a083c00f000e041a06fc01501be385a1cac44d136d0e4e151838f9e663de215ac5a90be1087e15a8d08823f0a5422980f1043d001608f863500090e362e189788717170c472434988be08b219ac33507a90d0e1a183488713170c48d4385896e22f20fdc1fb15d10e0e174831c86b3170c49f41178b862612002c11700090d4e08b86128693045c3644347822e13b21a2c1170d8d0d0e08b861c868302d40868d8a867b0be417b889880bf017c3d0415382a62e6219dce1d0c32196a199c3290815024e1768092838f071c3464325896a0c92198c2891e5d0c9617d804a818b114c2d28e291c81024e2548ab1033600ec18480c501261bd218fc6870831078e15181e2863b390c6858746863713ac34381b084b71a14368870906221cf42f3875884970c1c0c18cd10c86096c33f4117849612d408b831f063a3b4c3698746863317642fd41d981da0a746754117822e07643cd42d399de23da166cded1599018e30b80af095a02c407a806283b311340ec42c381fa04947268141025e02140bc407b80f63b2407d80f504c9076612581d9058501ee0958ec71d9201ec16282bb0182066c7e18140850b130c13281ab050a14420ecc4b5092a132436986b903b10b0e3cf824b096a0b0c16642cf87e206d2166ceb10e750b0e0738319063e124420e842e843f0b6410f4285814a02ea138cce51d2d09be1ff813501f23742136c2df1b4106a6091812d0281049e132850280c7067415d826503521444093806301790996060826484d33b2c1318265817e006a131c0c11d890976166809680c7120c031425785e212bc169819f00861c1c19f85211385092e08b879a848b075c131422581e209720f3c6b903cd07de1e182690819076618c831f03ed045e3bd81170496091208bc4bf03b2129408b824504da10f422d825707da0894272860f0e85095e0ec84a507da1394307825704c909b673b81d983b21e2a125c2fb04961e5210fc5a9061e1a0c0f34117848a089408b821e84bb16a40f3411784ba185c2c4825d0c1e12a41f6824505f6092c3d28eab022e0c6c7868f7f05da382c021876b1a520cf42d4800f09de347c5f3425d87da12a412284e5097e1c1412e87a4843f12a40c2824503b2045c18c831b0f260bec125860f0be6340c7588d110f1e0b4438084bf091a31f4213821e844b1144112425d888e0972135c03f1b0d099e15d8ab08497111c12542298866150c129421f894e087a0ecc22903b2183c11482250f3d07660ec83b5022e0c6418d8c8d19520ce419b80071be509961128734848b045c3c24229822e11443c2421f8c1e138a0ecc1d90452087a028c25500a108de2e88000845310f422d8229098233742e8800104ba170c3b8422984ba1d3a10fc21f063208a43078bde8453129c1da8117066e2b84292860f0c01087e0ec843d076a045c18c831b08ca09143a88735043e0a8c09e87770b8600047848bd117863af415541d9897a060c17d843d06320c7c18e81d90952126433786850d6e1034073819b05ae0c4a0ecc499045212f40c1831f063a19bc0ec86850d6e1c6c788843d06320c7c12e826508b608dc39f426586320c7c39282378816176c4e44229897a060c18f831d045208dc250866f0d0a07d211bc4bd03060bec18f831d09320a8c337868506220b6c39b4229822e12f40c182fb087a0c6418f831b063a08dc24c866f03b208a434286a90d6e1c6c4ec8f110ece102c20685d702960e0a11bc499097a0c7418f81830cde1adc254843d063218ea10fc74304ae1cd208bc1170e9608dc18c831f009e1e7c24d82251e26169421e844108a61c3c3ca872d0d760234095821f0825097617d824a84af0c6418f849d01de15bc7bc40518ba20142125c31f0636170472d84b90d89091621e8224847b0bec020422f8cda08ba11bc11706320c7c3a483f5046e1ce46a4843d0eba013c3c0849b05d216946ac8e42846f045c3a48237009e1e0211bc1170e92127418c831f047a1ca422f808d0b4a390438786bb0826039c2058179088208da11ec0ef093a0c6418f84531c82355c206423b898212a4272423782561dfa0fac2a31391045e0fa811707e6183c273422983060c7c18e8228845f1c6c72d422b895213820fac79f03ea060c11583f3097a0c7c18e849b088219bc3bf8709002239042548738845712f4115422d894a0fa2115c79f03ea126c0c1831f063a19bc33687090e363d742ec8f10845311dc0d241f58f3e060c25e81f4844b0c6418f85a509363564789421f81ce05e208bc43d08b2117c08b821f0e6107d624d81f4843f12ec18f831b0b82087c210411788b21e5421e84bb022e087e361871d1cf107de2d2849b081507d618c831f063a169471c8680822f0c7c18d81170845079e208846b0829078e22a8fe483bb0bec10182db0d7d076e6388b2303de311a0ecc31d063e19b20e7c44f1c9613d4389846f038f1af439041bf85160a4414287f080c705046ed809680bf017c03141bd81ea0502062c4c1018a06b2068c53701a211fa0ddc2090401) (ReplayFast.packedGroup 6 0x8be7758270839f340c2ae80991f4506fe56d819481b33dbc06c419d85f63ec47c840b785da3bd407c8141033902861fd822e80a3202c40884eb0142127c02887e30f9e0b7c2b182fb0bfa1c2438a86430c46396c6d087e9027a1f82028c5f9016e1f5416f83c50faa01443ed813d024e073c3e981bf0fa2024e239868480a3400c02887d101261f4a05bc3191005028624f80a10fc61f3c17d86468143028433387d481430ba42b1820306321c9c3dd818306063a5c384871119a2190c125867f05823e7c77c8e5b041e036c05c80b701420012275c81109d6013c40944eb9022202c40984eb09da13d43f187cf09e21eaa27ac3c5100513c617c8cf289d7183c25383f91a2213ac0268eb11a06139c12b8569012212fc07c84650282154c043834d074913b63dd87b50f4e19343db44eb8c1e0fe41788eb5009a2ac475884e704ae3b3c25f810708ca0d5c067882107490c6624f831889c70a0410c81dc89bb39ac7dc44d589423f5a06ccf9f1df23c4406c80b90b860012265c00119ee2fec2ee8c04895b32046578377161d11fe3d780f30fe111ae3fe828b1005111662a8b4f0776318a18cc2f70c8d04060808264822f045c00042b189220c6415883190272006419282db12550f662cf8c288633124409c83d906321b443218f6f12850f6600c8139132d069e0d3885c863312cc2e9415b818e340a09cc13909260ac409c80190926056c18c849308d6243218cc3c7125d056e34686bd02b50ac622285c10bed096e7aa89c281bf17cc06f41a5834a268209cc4c50032096c22a82b109263d6c18c847f01bf340c0528eb105e212bc0c2830904c6050409c80df0ad20f6223fc6110e650ac62498019096a115426486d10c8626741588f6f11250c662e8831885630c1c325425b8926006412d8493003212d422a84c90da21b4c321863f133a396c1588f7686333b44016898884b7115442f883d036317047ff414f85be0bec25a90070362096c34386430e160c647f6414d85ba125c25b82f9029e1324395814d159d11de3a286d288d70b6c192426d8282111a0e7c7df04da1f4a0adc4551e3d05560e789a0829f0b740ad814f1dbe18f40aa859882b7333416e814f02b63b7a233c2db10290a661578bcf06420a642dc43b3860a3e1216ac3b30ab60b52228c2db05be24b20a6c14d0f1905760b4815c829f125c0a741d985c60762193c43f0b9d0896229822480a3105c02842fd83f20c9a108c2fd0421106617c865c882b0bac30241d1829207421a1c2dd1aed0c6e17b82f91129078e24a831a81c312540f1401981c2006440582a31fc63db2197c455054616ca0f1c2df0e5503860f180e0865b0b6c02540e18032038424987bf0fb2040e16d844d1aed038607081031016006412689b286370b7c02542ab9a1a1c82070c0e10206006440589df10cd062e24b82dd0e55040e08184c50316184415542d18b122f2a0c5c1030316006416889df049a21c2168c81306361ec2081c10303c70064249845513c23c7a081c0190fce03841e240198032040c4018995134222ac3a086d30e16069674b891e820700647e38418803326540c583df05a212d41ee8803115625144c881e300320c1c249844d034a3afc5678ee30ae215cc05c80b7021e16f43bc8257065a2f7a00cc3070ef2124c22681a51d7e2b3c2648ee30ae215cc05c80b7021e1b4c2de86b900320d0c4b240199a060294758810304ae0d2c043801883c72174249844d09921b4c31f81a79db6247a0d2c4550c19024617780910c05062e0c581e30349062e0c587e6834b25140c5c41503c612440c584b5134226544be891e8317062c1818415096a132c3688cd1034e02e469a8d370ae615c40d2810f016e1b4c31f84c5089a16f41974343865a0892197c9950ef2247c76d885d04ae0cb45e983f708ce164c646432d865e0cb41a1418b831622aa20ac4911006062c20a87be87e71b6431183f2882b12dc26586d90c460f1c3ec402185ee158c010418b85a2114416884150926062c0f182d08317062c3e7441589260b4425a84cb0db2188c1e381e30fb10f1e17b8f9081c3131407043c58f6219343ec42ab824e0aaa168c995027a124c20a428585163a04310827185b63542070c3c501c109be16f8270824f130c1378127015602941328197817606aa093c4c304de040409380bb04ca0f1a080c2ed0202065a070c4c30be634442578d031dae0b440708284878b130c0c286110baa12bc6818eb11dae0a1407c80e1078a0b441ec445183c6202a1e3ccd5058e0f1c28844478206067a21bcc67197910ce23c8d8e884713cc67f41fb9da224f20f8cd1d1c5a09e20f4cbb103d207c47b541e9975207a45db4039807235b20edc1db03f62bcc0f98c36883b2f1c5538abb02b62b0a204c62d17f610245ea441b87020dd457b4419827a10564e089768827188c73a441185f60b7418984970d1a1af41df412189560482207c2fb0e5510362488fa90c7e1b4c22684c90b5211bc207421f852e3ea431f8687043e19ea202c25308750ffe42e83fd9f522592114c12b098608a46bf42ab827a0aac0df8bce87e70bdc33d43ed8072010c0bc43e9808604221f1c2f90cf50f6e277833e834f12dc0d343d989fe270a0dfc3db037e0f621edc1bf07b50f86789889c87b70a8c14b87ee87b31fec14e895c87a7))))) (q (q (q (ReplayFast.packedGroup 6 0x203a04fcce31c9a02ac052809e842f028407f80a1025602240bc4211896a10544094207840e3c72106c77d0ff1082e80082078da2190c4b441f385b620ca0f6c491077e1b6431183c70f460c5416e82a30f5107668008faf0da1073e248832e83971ec40f18870838b125c23041bf92e2267c482801f13760a4c17d82e4832b065456b8c2b03e63072094c18f025106de15e8dd6832f002c0038146832b06540f681f915cd065662281eb163d063e0c7841b0959063e1b7837b06fa2bea0c0cb0f182a0da458041299ff22c3208cc0091ded021e04580870035044606e8d66821f3a9479480d681d7133413940e59a8e06b206cc08507ee11741cb40ad877a2d32050cec9024a099204fc0bd08f611e40d681ab058a0304132811101c9007e087809f003e248417d82a30a4e3acc41b401f933e007c087809f029202847ce82ef1f0e167c17d8eb30a4e215c2298e7f0e06188c13888448143267c04f801f05de043c7c3859f01423acc09e839305f621cc2e084491cb60a8c71e40a181420e4c04f40a1813e028416d82a3015a027c151889b05f6043c18886850c860fc425e84191e2204342dd81b5108902b605082db013e04643428643117e3c442dd810f07e212f420c810d036a21ba050c09f07260b6c04f82a3003e043c04f82ef1e1a03aa04fc931021e027c00f82ef021615ac1f88811025214540928ec904ca030404480ad03c20f546f6858f0dda241204fc99f031e204405088bf082e03640c082fb036e027c0768940813f0b9c10183c70d0a092c04f40d9803e0a9c12a841705de127406c82fb05ce1d94189809f893a0b9c342868719a218fc77c8f9f1fae0644029809f01360012050c81105f6063c00f82ef021e3e1c2cf856b07e202840ca898f1f263c420cac01f054e0652050c1811186127425c80a0832b127425e82fb0302007c177810f1f0e167c1f8856b01b2255c050c44107f6396c050871b075a1ae41998c4c81b30bec173818104060f1c7c086850d0e06fc0c88cd10c86100c04f809b01b1063e00f88111d4221ba087c931021e267a0adc2a30db504a610e8ecb0252098c15380bf01ee04fa087c10f02b605240ca8f9d05f6063c0cb4195821e056c0c782fb05463c8409e8194832f21bc79389b0832b3d8479389b4831f007c06f81270a29056e18f89b0821f043c4cf413f9f3605da09bc13f026e09b2087c10f02920c7c0ad88ba81db0a2c076415b803e3a840a4831f10d212740ad82a111fd056e17c879105b60c447f985ad0d0a027c04d8cd10c8603644a7410f821e08cc028410f92a6014408c86870c7e043c4de886e821f014400f82fb02321a14344861f0406095416d82230f9a056c4e1859f0c86334445f89050f32060c7888cd91f3e114c33f85bd0b7e15c408785f1043615341a3415b80a2046434386630406073a08cc2db0546354200fc01f126103b62e18f831391007e4b8801f133e0b847c0820d10dd007e00f842502923acc6818eb10232026407382e101da080c0e2829b0416199433a83d904690466477831f11fd03b64a48217129d007e00f815b01da24843ee8837123a0bd448b8fb90b861a1439786ac81db25c40c7880702b6007c4bd81cb1292170c180886101da060410c828305c2080c1d9867f0cf218f4338811904c206540ec89a3021a26642cf84c3035a0aec7c3409385c2024c138418f82b6007c0cb898b04320a54170818f108a13ac13841978f660604103415b82b6245c00f8921121e3ac4073821082b7007c1188d031dae14540ad80a50986065a118c9710397007c0e588070ffe13743e041cb85c2007c7ce81cb114a22bc44d80931f31072e00f82ff056614244bd401f933e1f3416886090a3e0b4415787cd05f62044304830d0d0a072c00f888e8397182418686850396007e791858f0b262f2400f8bc48397220440e82311145007e7d6801f03961432168c2f1055e1f346148eb11a063c3429080d3019e01445e08bc5157600941b983e705a23c8a290c0430a4a35c42db8ecf020e166c7da419590c2140c25081948a3f0bec18886850c86396c09e89b6856b114c15a45158ba2263c00042b392820bfc49c415f8566189208ac1150522057a271c4490729063e17a82db061a063c343433185ea0cc20c7c181031d08ce79c8f910d0a334411988be831f03b410c818e846712f428a423181da071428f8b6c81d720743c48872800b03ac002420d9f5225c2103c7ff0fd6138c3fb418f8ce618fc0c7823104660824103820c8a3f2b745d2422f85b608ba28acd45131514260c184e3131508a61148ec8863f0c7c4a9421785f6243c14b82171e4e211210bc90f05b612bc178819b01ce16a446884f119de3a8a0dfc1810d0a1a1c33f863f0cc6085c0df4211923a0a0410c82d9042219c4284450f8ce6143a18fc31f0c9a24c2287c68704e10c7e18f805110de10967508970863f24c44378d0301320a5c10182d904e21a1c331820b038a241215cc5c9056606e617d8f64836f0b740db81b90eea0ae418f411b8b8a0a3c08d84250cfa0912286ce011785142e042801a81ef03dc07f801a8a1324742d488f68a07248405188608a0306dc0dc867e89fb12e42e08e950d82390a27dc30509eb240472d44f185420c3a276cde31d1113ae108868488e7167c713422f845e3a6a1e2c4990141) (ReplayFast.packedGroup 6 0x26e206fc1d9026e012c03d84b51d62340c073809901be072c0e7898883b304dc025807b096a25440e7c43f062d072e10182d90502143c13888f70d0e167c331825a836b03cc14b85ac826f012c20681b5027a21b419386d91066188c09b8840836b06d402541c5860a181a0dac85310661e0c170885d1082214c1408d50834f188c0c84193832e3fd468d80b283230b6c27841398b4a1bfc7fb40298b4a00a209bc3c710b904be04282751f3502462578d110ad2024207ec49101f90486226812082071244081412185ce3bc207ec4b505f60642041cda3010614f41d440f98a321552070c8230516209205cc491064e0fec6df40a19c363f3a04dc3671949021e05088ea8043088c0108027092206c2020c0890a1500860438041004e012c04d80b901c2008407c81cb137103e62498ea110da11341a1402181f22314010888c81f30bdc2498ea110360b7422683851a7d038609c880e8173021c4ce409b810e01044d740878136038401380410242021c24981b4810f021c249801901fa04941618e4d087a050407c80b88243026c070802700820484013844d060612dc0e288668243006407e8303096e0494043845109220b0c726843d02821cac07cc085025e09fc0bb40e18082026c0708491132a113425b84c90da618fc0d340e181c217e40c940e180323a844d0409b8096009c04d844d092212d426486d90c46062a04dc04b1155021e75080188083026c020802701c2021c25b84c5072a124426486d30e163c4c4dc4087898a073c1778f87095615ac1f88db31a9a02bc23180f907ae3b0c1d883af010e111c090834d0aa60ea2070c09b1339036e1a280db0c3502e625b830301c21cac16d8932813702e40208027009604dc04d8db30922113441c8d76826f12ac09b8ce3039f12440dac44d096e132436c8623078e0d0c4194137826e12442268303096e132436c8623078e084441940b98082009c05c8193896e064a05cc303096e1244226842f1d7e2b3c36886d3017204341f886430c7e1de47408f110b7606d442e81cf0292001448f41cf900626f448f419384322682020c027009601020c5c3c71115010645e818b1156124417b80411181062e455818b09223a8425a844d05ee064669f81c508cd062e455844d026e124478f86d90c460f1c3da89df102904de0c282ef1f0e12ac2b583f1137e02bc6a68e0b0cd20f5c11c848707620ebc103844702420c2c1a585cb026e10ea0a7c2b11009026e18184b7089a026c34686bd085d026e7c8831505461f62013c937004e12540a78944804f11340e7804b004e026c0c5894b12b20be40ec848f092e338c423418b8922062c0e78ea105f2076425b82f903bd062e4a38e7b0da20c9a04dc89304162262013c1cf0096062c4aa81cf004e073c25b82f9038a0be47508491096e132436c86231f2220ba013c4b7082e05243b084910e8e0c1c7688ebf159e1b4c029863f1d4220f4485800585ce064c04d8191004e00120c5c893113a0bec25a8ea1102e062c150887883bf071442141cf926e012c0f381cf00320a6a0e7c1e703be073c3be87ec839f073c0f181cf13be205a0e7c2ed1a9a039c22681fb096e073a0fdc89d07c2125416f85a50e1e0c7435d8e9083bf079c22681df050a1eda0efc2fb03be07ec0a6823083f714cc40b41df85de0bec7c3856b09560fc40c280af1a9a3b0c1eb80f90472090c12383b1075e081c223808702420c2c2a981df159a12d446384910659079e3f1845503f6224c25b826505de3e1c2cf8283085e35344df86d301ce0ca40f341e3896e0be40a681e3108d07ee44984b703f50a6e15887e90f6e1f9417c829389260762142c7cf05b612446bb428391261f8c14184b705550a0e3f1890b137a20f2105c491041509b6177810a83f7252c7e0831c8097012c0fd894484cb1f8c09c894284ab174466241fb83f6012c4b241db80ae2acc0ed41fb809609540fd42618b820e3212ac1ed04aa0c1404f885d092e07644ce42559d9202d41828977123e0e7c47582030cd61c7a126c49703b107ee02581fb10060ac4036885c84970a4473f4233934212d410cc383123d081e2458b5c83f7012c40184b5092e113426486d10da6190c31f839f1ede26f409e892e8097012c49b804b040e08640fd884d01be2454142895e83f708cc4b681fb05ee25cc4b784f5122908ce031884c84330bdc48a8285096a07144af8443027a25ba103c04b040e086415887f484330864759884c84331fd412689728363110c0d842078096277c3fa41fb80f62132025c04b03f6081c04f8840840f08cc15887e683f708cc10381ed092e07ea103c0190562086410387e8846701b44208497046607b40fdc24b042e10f40fd424b8ba20d64000423380da10443d5823189220c9416d882e8433115422187e8842314cc3ec41cb925e00844d740a1854611aa025c04b03da028404f8833050a214a050c0a1039507b6184821d054e15120e5c5d1000204ae2e185c1131102860508ec70256085c07f82c5057604fc21e827f13b9012e0e582b103da012c3d880df0ffa0a143ec41ed83da00642218f8b0c9a20320f6c4b505ee07120e5c04b1d6607b2025c04b0562006410c881309da3cd438d404b80da012c25a82f70395012e41c84b505ee0c4c24b804b0421086e1f580c104ca029c19a42198966)) (q (ReplayFast.packedGroup 6 0x19cc30f8025046a063c28b81e281030214044816b02e2033c064808084cb390c49a415f8522057a10bc45b042d057e2e183010b4a092c717815f0df5066611f8198836b06d4151802084b73f146c1424d85be39a2106c20d050e073a119c3730465006600c8f46803f006400f40518032014211cc0190a0508ce00c83e6846300647a2422d80323cc2112c0190fd5087e00c895a843300644d8421180322502106c019130d082e00c88ae840f00644cc41fb80321eca0fbc019126107ae00c892083cf006446841cf803223fa0e3c019129d06fe00c8844837b00644a441b5803220420d2c2af064207445b6419f80de01841d2419d9c360e920acc15916f9054e565815317fd062e22c84bf045905562548ef4825304a44b7821f10d904a60ce8128829b00640df4129825205344b7876d1231053609482fb200620d467d89348253006400f860f009a0fe403484b1025201c62b58071086609ac3344129922a04a40a68499036905360de8834825306f44954121824210dc6338c6d0bc23322090c59f0d96319c65f85e718dd040e0948103024212b41b98c8a82430dfc7ee40fd8032241206fc019135503462d285a911b902e616c81ce80ff117c3b4406988be01a203ec5c1060e17b2031c0191315012e0f580d0808700644dd40278032263a010c99f003312d400c8021009601fc01340198032010a013c94500330064010804b00c612d439086d30db218fc3118ed9004d018e00c80fd0042012c7598f6d0db2188c1e68154804f0f3442e401981be018c00c84970042012c1f983be80331ec400c84950042012c03188030b563cb200cc063029e0062010c02100fa12d403187b7004e224c03fc1c7079901f603e84b50042062c390407d8042018c3df4021804201fc2488307096e009c03e894480ff0084021c0630fcd0086010804300fe12540fb8965089e274203fc5f900c600844018f25040d010e021802100fe053425b81210e4101fe03187f51f520b8c7c088028087010c01080630f620c0c25b8491109a01f442e4043860612dc03180210032082c0d280b9008612444b9807d85b20e72021c3f1015e15ac4df82f1033e3e1c08380431d9e13fc03f807d059d02e605c802112de12440fd41a58042082c0f382d90349082e00c84b701be268439089bf0da60ca435c822512c9062e36c8623031622aa103c7f51d4e204a0fdc29505b212d419e839a83b30be40ec41f788ee1d020e5c5c110a906666bc8add033106c67678d828243048436941ab81de11fa05ec0bd0355048e091822081bf018c40140b98172037c0d880210416089c44f41b18096037e11180b9098a037c0d8861100c60a620d8ceb30031037e05c85cd01bd02e6031802103621fc40e5820d003215ac4df89c30652167c05c41e780c600843fa41cb80c600840d887f105f609343d641b180c6400c401414f9d66204a00cc063003203f4407806301fa202c0a783070525053e03180fd0396200424987e30362053a0e5c06301fa00640e587e5101a1f5c1e3868d0d7a0c9a0e5c06301fa0064407849300c603f40f382d900c6006407e81cb0fd2400c3f141e78042012c3dc41cb85ee072a0efc5c10715074e414858d10d906f62208316817310fc05c414f8032053a0c7c29d0569024e14b8092826f12e475d4103887a063a07ec149056103461b080d081b3065c0bb40638206247c226810300c60084262849103f603642da83d317f603f422e8137096e132436986ab0d721c2c74b899307be074a09bc8b1037a229a07ec0d9020607ec248806303ee1324369870b1d2e268206cc1fb020604dc24880fd00c600847588d0301ce026410380d903ce12dc26486d30ce6077c4b085a911cd081e07e81030922018c01081f709921b4c35c8eb101ce259434c899c83f703f4081813700c600844548963096e0b842d4831d0e8e266c3698eb10ce6039c75188e8837b3a5c38886af0e261af42b181bc83a7259c19585a90b6a102c23a83c3078208243088c9503a630ca0fbc4b3096e22b20f3c1df114d078e1bc81f91c1906f61ef849306560e6423883c081b33ac468181bd04ae03620efc49307be0cac22581df0da6131c238846f03ed077e35586b90cb1069622684910349073e16981ce839712cc0e541d985ee22720d2c2f90349073e17a90048397110c26741038206072c031874d1115072e08180630db2188c0e582f90206008433d891483971b6431180211f722212081c1030042018c25a82db0922228414b844d081d04de07e8eb3046603f478682bf05ae185c07a80b1015e072c25b82f9092204dc05a8f48826f04dc1ee8d40839703f430b80e71d66018c01084910396221432488908397018c07e8eb309223c3416b861701ce23043248027078e397c34341379466142c06b41218c7e0ff207ec0fd00c6113424888ab096e1324369863f00420ffa07ec0fd026e04840e582f901e623c20e5c021122904860908136834b12dc267413782060be425b84910a0a00841d3883081fb113403180fc81bf400c42e406381be04dc03d899d026e037c0e589450096018c0e78f6f0e361c2c0d241cf860a26cc7d58e4a8397124406f813700f63ac476b80f504d211344a282611ffd037e09b807b01be113402584b5062e24ba06fc1d905ee124409b804b00f612d406f81cf008a) (q (ReplayFast.packedGroup 6 0x6425484c101a6033428841b589c2123c2d840c5846603120a6cff501ad04ee58783bd154900a624d8028824f0ba427e409f9bda37647088d148087037c03b8636804f163c5624021846617ba00fc02f1055006600f804303ee00840138225029a027c0f68019024e158c01781ce824f0084013814d013e07b400c825a813f0894028849b004206d41c7809f0032185204fc1f70042009c112814d0202086413781be804f08940a681c702760b4c0f3820703d6082c2b18e970e2206f41608203041e049c04f802683cf08c409d849b045a18520e3c1f7038e0894010813b03ce0c6410641e7827609bc10c41c783ee0684112813b03ce06f400c81c70422126c14382418ac60932112c01f008600840a682410cce079c0de8225053e0e3c03681be8483053412081e7037a098c0f6822d005d098e14981e684830b4c1208e4284b7126c2d842418e2a188c659802083fb08cc5e441758a762faa0b7c2eb05d220ca080c30904c602dc23c81ad19aa04cc063810082d3158c0268862814f116c094406384820234031816902ea05bc0428e5107f20b0c24481fd014e16243b94241811a018c0b4817502de0a741fc81371ac20bc412d824108110bc618b8be517ee0bc45eb4327866a0c841938bec866b2f5416a8bd285230a445f7433397fe2f7c1938c08862f0ccc18b832717a10cce5f1830117a90cbe7938388865b11ec1e88e2d08d90b3e67888708443023413584890b6a088465382d5193d088618583011909087e13585b5191e32f41788caa826f12fc161841f026d07f67e582210551075e30a887081fb09fc36d4063859e00840ba80fd011a0aa4794801f04fe01cc17d821f01aa033c726883900c6075c187868b0cc207fc0fe854903862d6c16a8bb4843f007c017821e809f0ddc027432b86f2013a193c375009d0c961b9804e86430dc4027407580ea013a18fc37d009d0c761b6804e862f0da4027431186ce013a185c365009d0c0e1b0804e86030d7c02742f186ba013a171c35b009d0b7e1bf804e85ab0dec02742338a9e013a09bc45b026d06ae0d5847e804b0094119405580aa0b8a026c04d003d0a76730801e8217042c00f4005893a001201ac4a90cb600d436b412f82e205d4097429186de013a124cf5f0492379c7f5814682ff147479e414385aa1232047c82501e62352030c0611ed21bdc0a1400f82fe1074028400b8016003c04742858a8e14f40bd40c3802a003c061410382060eac027426d809e1194081425f877a3062125c04f053a1b7c36e41ab829206aa0e8c5b503a203445c0423789823d446b54087810e0a94150828f0ff5042e177860f021501de03b804e81370ea404d804e845337b46f7817a83eb0a645a283b9168d05ee1d28285009d056e195804e81db12e42e084490bd901f625d807c81bf115c027c04f132101c618081f4809f01c4076815b009e037c3078051101209b480187f2809f056c027822705e223d20adc0ed05ea037a027c0ed01be183c02784a700e20fe43de888905b6056c74988b681db097c4d6407181be0fe4038829102f6092c06f84bf1d56116c033847b086a219431e868501d905ee06f83f905f608dc755845b00ce11ec4328229117233c4322827f0516039c0bd897e846f08dc06f429181be0fe414882df046f0bc411b8e4910fd0b7e755845b08f6129411488b28523037c1fc824b097e3aac22d806708f6129421a8865134e1c24720424b85e20b7a038c0df07f201343078071134a037c02788b501be0fe42538eab05f6092c3218e5b1351092e06f83f90c1e01347308071094e3aac11b843d144e2fd425882fb0c7a1a1435b83e30496219409484a11fae0a9c7e883bb17bd092e75b8eb112d6039c1db83c483eb0a442e1824b0bda1bf42348f7c81db0ed407681f50f0e27244bf805101ce09fc0bd42ff8c1e01c402642f5897e0132178c9a905f6396c209872285bf23e43b688f4853b0a7416f8b8506fe2e1a16fc37906e62e2a12ac351001a003c2004237930208da11cc10902f1063e30784de824f08e410340278bf20634093818f09c6118c308802704a90b4e16f82e903d504ee00f80428183130c060813a859f0a9c0a641818b4a110474f409b83020b3c04d82d316050b96279900c85c714d46dc41fb8b8621420d5c1ab01e221220afc85102be218a0c7c18f03f50a5617b829485b331ac62e83bd16910b4e167836516310b465d38c3d1eb22b7a167c18101360dec1b18b0481370dfc1be809a8303060460a838106d6326a161c47b09010ad617b802e834b04140d24285850a1f14268894c85672e54563814b16ed0ac65c9814b16e90aae4748393104d0a765548aad06e22aba14dc5d103be000214ccc5118be0eec5a542818ba20a0214bc2ad04910a5617c88788237046c4554293803200be24d802e850b1f14142837306b62c12142cafb06ce31e2141c0d5010235aa140c261000109d623e8dd484d704a41e94269894a0f9433484831ce508d623e8da4826f0f44755400380063a7208dc977128a23ac08d899c823b13bc79f405b85f6396c38e86c3026e110425c83fb0b82108402d861f0e361ae438b85ed081617ac14582a1023a14b41af83a083c73adc0c7c06d00a1047e17d87c68227114c07885a9052a0be416c84bd1f7239542ac86870d12047c0b185bf0226) (ReplayFast.packedGroup 6 0x86010891e805704f4012c133008d008600c84c107ca007c026892307de016c2c784a5004239dc0128cdd0026117c01183c906a207840bd8ded005623343b688ca8057117c21e82a104662b34187823702e61a242398250804b0064260804d004a04f41e4802b0f8600bc3ef402b8a66007a012c01f00321304026892307ca162473b846502660f2404385d1061e1a1c385802d04c9008600c84c11cee007c0c6804d123e029c01282f70041009648887cf0b0e2422010c9151266160c3ec401f8032007c41980cd047635240d685890042185c03680e31efd008600f891f05f6007c4948019003e20cc066823b0b12163c0d68d490042405404580930f3a030403d81350676021c0a081f28043006400f8833019a12a4260804d00fe004402882a30042006400f883309520334008823b0b1e06b46a484c1020202dc0aa879d1e1601bc7b8819f0e0e06747f440219afa075c24f8614803f0064260801f00420fbc1f28e77004a06b480a858f02a50096012802b10b9011e26080471ced005e11981910542005a015c2db03a5009600c84c1004239dc09e845b0792013404382cf10c605bc0fd8e2f0f5d008600f801907f200942c78021005606b480a8093018201ec09a833b028200d40bd4093803212a4232833b050605ea045c13d008f3924232402180321304026804705f6008409e8e4900a2022c416882709ea20aa045c2db053e1b6c4364021808e0bec00c84c1009a008441d8847107e207c143849f01150086023801909820134010882d104e03841374021808e0a8413886870e163c4c0238019054209c4344861f05b61304026801f10b206e42e1809310ea213c010821700a1011e01285890b1e0064260801f10b620940b482331801009600c84c1009a0fe411d84e5091e009404c8047107a218c42d8169040616942ff40478032130401280c719aa0b140d78d8b07f2139c11d804700a205b40b38f8d014d020679581450165011e00c83f90476130401280c719aa0c2402382f309ca01342478080804b00641fc84c109ca123c11d804d004a3924028885d01760a7c41440bb85f60206040808b908e090441f408190e209bc4334047808e20941468850808f0a7c1448822804b00641fc84e70476009422d8158808b07bc1888c3a806f3184578831118b1009600c83f9021e0094260823b009a01441568087006e076c0e84037806e37b404382ad00a20f2400c802507f2035c26084e509ce08ec026801f008a1dbc19182c5057605fc08e825302f500de04382ad00320fe426084e509ce007c232810f0792009406b80bf08f608ec0268037008a1dbc16282bb1fd204747ca8404808b0ab47e8808700a210f4247810d202a057c0bd858503e618540c4403780a204140e88323159a02ec1028046804b00641fc84e7087a1304272823b009a007c06480cf091202046c581af19aa01440868d85196a0b141798309006e0a5c0af82ad010e11142478189008a212a00fc0190982061c1fa8d75004a0324067808b011a362c0d78cd5021a2ac416282c705960bcc1848d4700060ab40438f9b1bd6081c02d805103a203b42738763087a007c0af40ed8b1e07a202dc0190192362c06784c107ca39dc2c48dc307a9009600c84c11aea0fd40d080ed07ca0d240c5858f0b1204cc15680870ba2049c02d81cb18c2302c5788c6f004a07e46298ded1845049e00c84c11cee0fd40a983871efd03b600c84c11aea0fd407684a900fe0044028812705b60a8c0da81d78db626e20dac019098235d41fa84a9002201fc028812705b60bec1518f52824f06b408689a1024e2672076c019098235d40d081b508be1164028805b03ae20f443185a510be0c1415280ec83af0b6c17d829f003f007c36d8874803f1b6c00f405b904a20b441585a50936016a0dac019098235d41fa84e70b1e162404d81031c0237b40eb805103ea0bec106882d0556158c0da420d9bda1bb20fac85b104a05a402441d790ba00642608cdd07920fd4273858f0136380408184e1091e35d416d81f504fe075a0fac17d059a073c086882d09fa20aa0f9c29904be07d20a9c1ad00323c3430b806d02a606ba0d6c0191b161dbc063826682b317440e580008267130418486f5035a04cc10d41538192038c0bd413b85ba07ca088ccb1193a3fec5cf40eb82762c72032c2bb1a55013e027806500321294106805101d6044426d858f041e0cdc70e848909de035c129809a8223139c06a815317be2ffc565811102b1013e03280190652083c26d80d517fe013c565420f80ca0064273858f0379019600c84d909ae08441078bf504320c840328d21181108665fa83251595084600c84d909ae129410842139c360cdc30c852504a108465ef8bf5040a122460482df1595083e5fa82e317d5083600c845b02620a9c196817c837b0ccc26d8327037904fe106813f17ae0b8c5f2413f86420c2c5e840eb8952006206fc2a7043a04fc15d80ea8043037c010407188a601c2106cbe117a60c045f7420b8606328a103c2e11225074608281d083ef116420e40c591d2266c062885a82b7056c55e41ed990e32841818b1483d72c241718b1283cf08cc56241cf88b6341a02ac53500aa084c37141c78dc209e20dfc48f047906f65eb829117ed05d67a784f901f1034e5fa8bdf06420b8c0ba8c08819b)))) (q (q (ReplayFast.packedGroup 6 0x5ec0f28dcd0299009e035814c802f059c0d4865a801b0c841958b108013170472d8e3b0bd50006028800d0012009c000801908b60a02000c01908b6117c21e827f0ba20bec02580170002045a00bc8331056072c00b4001865e0002025c13b01f901262c785851a2500ce419856310b500ae0018019014e268440c88a9110e38cc44f40278032009c006400980320034004802783c60aa2004c0510012009c00c83f5011a1d8c2c781031d560124019802a8093040c001801901ae0464015cd6d09d2108c26540278032002425f804d00120034028802b00960064273827f00c6163c2c48ea90792040c6f686191c3a0cdc024817901ae108c08680b51816009c2e188de80970064273827f00c6163c75483c9020637b430c8e1d066e05e406b8525021a02d402582d115a2065416a831f080e2aba025c027134223a4023c5631191009e001813b061e1a143438cd10e16068c43b8f8911050026006801900a2009c1fc800880730d44242814c8013000c00c806309ce002419c8038804f003400c805107ea023402384ef0096009c1d1404b808e13bc00c83f5011a146c013809a808f000c00c83f5011a139c004833f0073163c08140098012001c0cb817901ee0aa2017c4ef004f0d5c6d8814c802303d432d400d80a2000c008800d0192033c013804d1a060a74241803902e202241778ab904ba04ba013c0d5019e006401384e70b1e16241e48061005e0b5c558813a805f17440238c5b025600bc605828b0159011e4d789251305009e04680cf0032000c0b8865b004e388c01b80398252046a01bcf97049e3f142aa402781aa02340428f29091204fc1aa84ef053638840f4401fa006234c12c82b910f5003600180510032004400f845f006e0fe4013817b0062134c26c80cb138a0d44242834f001a035c27c84f70166061412a40378672186406c403180320fe41a884851b2e0d3c006800701ae16540598c3503c63b3c61440278032014400f845f002214ec0288e310b1e009c0bb817f00ae0064028802702ee05fc2c7801f08be08142c28e3107f2004401885d103be23ec60583b9192d00c65d38031008e00e41118037094e06c430040478a26145c6414031974e3ff40188af6807301640e4864f0caa195c3158079156a2b7c58086cd15d500de2da80d117422c4c64f8c3f00963212013c58f0032014400f845f040a38c41fc8011000636ac06b819303c620842da85d103b603440ef81ed0047008c63d831115f9008e19281ea803f004400c8051000605f400780dd028e01bc1fc8e510027163c04d401180a2006422d83f91ca2163c008801302fa003c04d810308621c1c0904013824a006422d82350192033c0468041026e025c65a8c2080230064011845b1ca2163c1fc80670022023424481bc802305f4007810301ba0fa2001c0190022000c09e801300a2085c76482a90192073a009c01f000604f41e48149010e149c00c80030982013409e8011003e2684009897501de169403840138032000c09e8149010e0ab41fc84c1009a004400f818d002600e4013803703e6162422240379bda00da01cc1ab020a0f4c5c040378142093c7f480e480270064001813d0292021c15683f90982013400885b50872004c01381f31fa21c1c0fb40278032000c09e82ad003e063426080c71b1606bc66a82c51f4e3e82009c01909820134008800307f210e409e8087055a033c01c81f28007009c0088019000639240288393003d000e00182610032130402689a10022007c02388e9132e25d414781808007000c1e4801f00320fd400880370026023422f80690106163c0818ded008b174400086ed03bd00de02880870a4d000e001802b87f20062010c05d02f5000e008801f031a006426080211b163354184802b010200640108d8b00ba004401580191c3a007c0c68ff5019e00842608cd5061201ec13082cb035e362c0c382c700061744026822902f607b42c784e70f3a409c01b8249049616d4135808f008a2ca2015c0190982008466a82c70056035c141808908fa025c05e407b803213040108cd506120b140d78d8b003e063403d80cf02ba32d40158f9b025101ee00f818d0022006401080d71fea01ec2608cd506120b140d78d8b1c3a040c136879d204e3e34094407b803213040108cd506120b140d78d8b009a007c0c6858f09ce1e74813846502ea04a2010c0190022007c0c680c9090a0084013812900f6163c10280d280f713040bd809b1fa2084c7a840278022265400c84c1009a011c4d04021890a031c0648027004101864d08995008f26744a284fb123d009e0088051090a032400f804700c223ec03b8abf15962b04185802680c3028c790892e808f004400f89950146247a015cd8b01ae002c0304025853e010a010cb3716720c4454f4011803213041f285890056009400c84a507921304026801f00420b9c73b843d07de00bc14585c3005a0c3c36d84690d0a016c00b80470022254202dc615120d011e33b824506820852017c98d005e238a016c28b1cc90096475801907de016c26083e50b1e39dc25280250022030409e845b04660784156808718ba0b345768325189d009600f8019098201344d084a307ca0fbc02d85890b1e12940108e77087a009413085d1005a01fc0438138805b08cc65d8b21062232b480a84851b15) (q (ReplayFast.packedGroup 6 0xce419b800709de0cec00e81e50dda0aaa00ec01908b20cdc5708023004e383c30c8223067613bc2838339003a38742448205000200a40108ba7005601dc03a814b0392193c69186e7005e0bf45a9802d196d00be21e8111005a2cbc2168b50805b06cc1048833013a03a41a9402b89122b02010c01908b2000401082df061600ac2168a9f077a0aca015caa3077a2c1a010c01908b2000401080ea8053006422c8b7116ea0b7c5534027800205241574023803211640008023040a12247e8861906720cdc5708e1d000e13bc292802905b200ac5758151063a009a015c2df15420ef457740298002079416688d901e216a45c04023803211640118bc517820c841718bc907222f0a011c01908b22aec0118bc4804f10b462b4023864a2f02010cbef05620c442168be4803f02bc30b80a9020e373a00dc2a50001002e00081490032033c0058034802f0ab4157804f1d250056343863f1ef220a2009c8eb00230a8c000400f856a205a002c0011e420012004c0190de6033c1fc860f1852208412b8f7b0122091c1428acc800b000c4558227000300640028001094a0fbc755800905f6004c09d8129001e117c21e810b002a139413a809f002208cc1508017061e0a9c344861f025617ba00bcc710216161401b8d950865005600280090032000425283ef1d56004c094810b05f604ec007845f087a163c2c4801104660a8418786890c3e17c42f780150b3e16ec067812b054e08740ab827704f23fa43708228802b00640028001094a0fbc7558009002604a41ea8ded1792018c153810f0089004e0048019001e001422f8001094a0fbc755800303c63acc7868617015e004c15e82bb01ce05c40b9816701ae0f2c2c78485076205ec77982cd04e6034400f88e50172236a004c019001e001422f8001094a0fbc755800300123acc7868617015e004c4d082d702e205cc06b83cb0b1e12141d8817b1de60b34018887c80130024000810b134205bc00c8005000212941f78eab000622ac014899c8013005400c8005000212941f78eab133a0c1c00c800f000a117c21e8017109216a441282330011005e73c871b0e161ae400c800f000a117c00083ef0d36390417f8966802b00640028001094a0fbc7558003115a206444f849d01e60714449401387de02c40578268800b200c3ec8005002e0be425e860b0e46069c3e540058fb2004c00a82db002e0be40c184bd005a170461386850d0e3344280863f1df23e7c02980050f6100560a780008027005c17c82b6801f0064007800107de139c05785890df1003e0078803002a04ec009800f0f62003c61386870c7e3ea43fa401780061efa00ac003001e1efa009c003001e1efc00c800107de1294270800f1006003c00c830700020fbc009855d0cd2026409d87b106261a1c31f8f568027003c3d880010216248c007801305f20c4c343870b1dde204a009c803001f000400c83ef09ce08d473b84a51d560a742c4858f013e19a4067809b1a32003c3768011920e240c4fc8eae801f23ac00c84a507de3aac273858f1cee162433480cf0136346411a809f0dd9000600c80510002003c00983f9002e004400d80cf020600fc0598015004204c411c40218036004400b80cf020600fc04d802f0205006e00880170036000c0648103004204a414e8060804304c40bc83ed0186042200dc0d7011a018c00d81f10262358200dc0190586006c25f85c680370234244829d002e00440468221043d0046008801780320fe42d040118022006400b83f500ce040c04d801b01560cfc6b682e50995006e03380d70cb636c407d83da802f006419d83f90205004600c80c9019e035404480851562004411a801b057e025a009c01907f20064028845f0002000c009803900a2000400780270056006422d8017025a004c22f80210032116c22f81b10dbe008c2c28ddf04d500ae00c845b002e04a40b68167025a004c22f858f005605ec12586e11fe2023c27781cd159900ae009801908b60104135802a80830064269804c8057006422f83370a4a13bc70d858f08b604a401589a103ca0c1c0ca882511aa33d4476402780a2000400780130032116c22f843d004e0104269858f02f6386c30c833906760cdc0bb8007025213bc292827f009a00ac13581e5032a01f4476404180a2000401380130032117c020804900960b8c1888afe80972c2c1928c7c80932c5c1058bd28047008c64f8b1306063212020c01908be000c01cc3391c3a046406b4031805223b2013c019004e12a422f845b0dc200c40b9819b1c8e06da006c195001900c600c845f08b61b84018400d801a2c7c65c8325191d00360068039192630e402a8b6480730c841958b12801b003464840319c8e09e2013c01908be116c01c80138032116c22f8063010a05ac2448013027e09ec0e340139a5a366c13c400f800201440078085002605ac0b880de8027021406a80cf0192006416182350026010407b812280270a9c10e8097058e0afc7cd81651ee5003e02880010032078c013801907f200642738013054e05f4096800f01fe04c401c8ecd005f00bc19f402780a20004153821d0032078c22f845b1fa20fe4025804902f600c4013860f06aa150c02c404988be0a9c10e804900ae14e402cc0650239015e153821d01f2155415d8f9702ce09ca025c6e1050a) (ReplayFast.packedGroup 4 0xc00a88c910fa237c4d0882505d2045200ac003000204ec14a8014802f006422c843d0002005c475813b05f6005600a830e802f000403b8233002e268400ec16f0002010c42e4017800204ec17d816306260704073868b0d1216ec33086390c3e08040ff81610be2070c0ea810d0b3e09441e7400d801a0002003c001000e00361528012800f001c011801908b200040a48589002d001e00380230032116425f8001029200740108027030a12a427280cb005215fc2c782ad055e05ec10e86f31dea0bb42138e01018e029411f824302860034179802b0b4a2682015c6ed0932016a014c2f50031009e01180270002052400c82af0c1e344a013c01d000e008c010805f0132006422c84bf0002052415682af009e0874272858f019605ec01383150d0e18fc38584d510663a5c416807702b5009e216842b00022684700827d059210a404a80b3007600f415986ed008d008600e8007019e017a00ec0230032116425f80010292000c15682af009e007403980cf0016013427280c50b1e0c6c494813b061a0aac34582330cc22cec0dd8c00803b0064000814900460ab422c82af009e00742c78e92803b0064000814900460ab422c82af009e001c0bd8e01003a3bd40cc86ed11f5007622c82ab00ee079a003c01908b2000410284891c1e))) (q (ReplayFast.packedGroup 3 0x5409d8295061a1a1c31f8f79106620b42b18826801f002c0038019097e0fe4115818f0002000c00d8015002e00740ec8527001d00760058007003212fc1fc822b0002158c1c78832802f001c00c84bf07f208ac0c780030002002c00d80150636005c293886a802f001c00c84bf07f206fc270401593422b8c019400b8032001c1fc84e70b122fe42298000800f00641fc8019000e129422c84bf000205240068015055e002c272858f03f9002e0008149034a00040a480030016007a00ac007001a01b40858017002a006422c8001003a04ec012800f800621c415b82f9001d007600689a10032116400e40158002) (q (ReplayFast.packedGroup 2 0xb6c67881d6801f060c3ad88cb119e23f416d822f097a33e408f81dd0ac2157c19884190a6216f406d400d800e00144b781130001002e0038005133a003400380050002000c005838f1035002e000800d000e001417c852710d9001e00c84bf000e39dc0058007003212fc1fc822b031e0004001800f0026) (ReplayFast.packedGroup 1 0x28007133a000c0028007117a000400c8005000e002c006806d0de600442548ef504460264007800905f2004c15b89348027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20377 : (runProg 6 (evenMask 217) (s20377,get4 s20377 0) p20377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h42 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5003 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1015 u24 24),(R (R Z6296 u16 16) u80 80),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z7474 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3205⟩,⟨⟨(R Z166 u8 8),(R Z5203 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1414,Z6640,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z7742,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩,⟨⟨Z502,(R Z5388 u84 84),Z502,Z502⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6848,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2517 113),Z3861⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5666,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1838,Z7245,Z1838,Z1838⟩,(R u120 (R u88 Z2876 88) 120),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5075 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,Z7516,Z2210,Z2210⟩,Z3337⟩,⟨⟨Z266,(R (R Z5239 u39 39) u103 103),Z266,Z266⟩,⟨(R u60 Z1431 60),Z6720,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2338 45),Z7774,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3645⟩,⟨⟨Z539,(R (R Z5459 u86 86) u96 96),Z539,Z539⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6872,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2554 113),Z3885⟩,⟨⟨Z724,(R (R (R Z5730 u39 39) u96 96) u103 103),Z724,Z724⟩,⟨Z1865,Z7374,Z1865,Z1865⟩,(R u60 Z2947 60),(R (R Z4644 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5107 u39 39) u87 87) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1348,Z6428,Z1348,Z1348⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7612,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3454⟩,⟨⟨(R u72 Z331 72),(R (R Z5290 u39 39) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1487 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z7830,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3716⟩,⟨⟨Z559,(R Z5527 u87 87),Z559,Z559⟩,⟨Z1765,(R (R Z6944 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2614 113),Z4168⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5968,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,(R (R Z7434 u16 16) u80 80),Z1945,Z1945⟩,(R u63 (R u60 Z3005 60) 63),Z4932⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5143 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,Z6548,Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u124 124),Z7710,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3512⟩,⟨⟨(R u65 Z441 65),(R Z5353 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),Z6811,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2483 u80 80),Z3773⟩,⟨⟨(R Z590 u16 16),(R Z5598 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1822,Z7090,Z1822,Z1822⟩,Z2753,(R (R Z4377 u87 87) u96 96)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6064,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7453 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u60 Z3062 60),(R Z4967 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5015,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R Z6312 u16 16) u80 80),Z1114,Z1114⟩,⟨(R u42 Z2156 42),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z178 72),(R Z5212 u86 86),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1419,Z6656,Z1419,Z1419⟩,⟨(R u109 Z2323 109),(R Z7747 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3616⟩,⟨⟨(R Z510 u106 106),(R (R Z5418 u86 86) u87 87),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1591 93),Z6853,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2523 49),Z3873⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5681 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1847,Z7257,Z1847,Z1847⟩,(R u120 (R u88 Z2881 88) 120),(R (R Z4589 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1321,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1321,Z1321⟩,⟨Z2220,Z7552,Z2220,Z2220⟩,Z3352⟩,⟨⟨Z282,(R Z5259 u96 96),Z282,Z282⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6754,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2359 109),(R Z7781 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3652⟩,⟨⟨Z544,(R (R (R Z5473 u39 39) u86 86) u103 103),Z544,Z544⟩,⟨Z1712,Z6881,Z1712,Z1712⟩,(R u113 Z2558 113),(R Z4079 u96 96)⟩,⟨⟨(R Z771 u80 80),(R (R Z5762 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1869,(R (R Z7405 u16 16) u80 80),Z1869,Z1869⟩,(R u60 (R u42 Z2962 42) 60),(R Z4906 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5116 u96 96),Z88,Z88⟩,⟨Z1354,Z6444,Z1354,Z1354⟩,⟨(R u60 Z2252 60),(R Z7626 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3463⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R (R Z5316 u84 84) u86 86) u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1491 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7840,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3735⟩,⟨⟨Z565,(R (R Z5537 u87 87) u96 96),Z565,Z565⟩,⟨Z1789,Z6986,Z1789,Z1789⟩,Z2628,(R Z4211 u96 96)⟩,⟨⟨Z907,Z5988,Z907,Z907⟩,⟨Z1961,(R (R Z7438 u16 16) u80 80),Z1961,Z1961⟩,(R u63 Z3018 63),(R Z4942 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5160,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1391,Z6564,Z1391,Z1391⟩,⟨(R u45 Z2297 45),Z7716,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3536⟩,⟨⟨Z460,(R (R Z5364 u84 84) u96 96),Z460,Z460⟩,⟨(R u29 Z1509 29),(R Z6817 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2487 u80 80),Z3799⟩,⟨⟨Z599,(R (R Z5609 u39 39) u103 103),Z599,Z599⟩,⟨Z1826,(R Z7166 u64 64),Z1826,Z1826⟩,(R u120 Z2762 120),(R (R Z4440 u39 39) u103 103)⟩,⟨⟨Z991,Z6140,Z991,Z991⟩,⟨Z2067,(R (R Z7459 u16 16) u80 80),Z2067,Z2067⟩,(R u60 Z3072 60),(R Z4973 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5031 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R (R Z6320 u16 16) u80 80),Z1161,Z1161⟩,⟨(R u42 Z2160 42),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨(R u1 Z195 1),(R Z5220 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 Z1423 60),(R Z6672 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7760,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3620⟩,⟨⟨Z515,(R (R Z5429 u86 86) u87 87),Z515,Z515⟩,⟨(R (R Z1629 u16 16) u64 64),Z6858,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2528 49),Z3877⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5709 u39 39) u96 96) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1854,(R (R Z7300 u16 16) u80 80),Z1854,Z1854⟩,(R u120 (R u88 Z2885 88) 120),Z4601⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5089 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1328,Z6366,Z1328,Z1328⟩,⟨Z2235,(R Z7563 u64 64),Z2235,Z2235⟩,Z3422⟩,⟨⟨Z291,(R Z5266 u96 96),Z291,Z291⟩,⟨(R u29 Z1468 29),Z6766,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z7798,Z2382,Z2382⟩,Z3689⟩,⟨⟨Z548,(R (R (R Z5483 u39 39) u86 86) u103 103),Z548,Z548⟩,⟨Z1735,(R (R Z6932 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2586 49),Z4099⟩,⟨⟨Z776,(R (R Z5791 u39 39) u103 103),Z776,Z776⟩,⟨(R u109 Z1906 109),(R (R Z7412 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5127 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1358,Z6512,Z1358,Z1358⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7692,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3489⟩,⟨⟨(R u72 Z392 72),(R (R Z5335 u84 84) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1497 93),Z6799,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2466,Z3758⟩,⟨⟨Z573,(R (R (R Z5560 u39 39) u87 87) u103 103),Z573,Z573⟩,⟨(R Z1813 u103 103),Z7001,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2651 u56 56),Z4247⟩,⟨⟨(R Z933 u84 84),Z6004,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1971,(R (R Z7444 u16 16) u80 80),Z1971,Z1971⟩,(R (R Z3048 u124 124) u127 127),(R Z4953 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5170 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,Z6580,Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R Z7722 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3563⟩,⟨⟨(R u42 Z475 42),(R Z5373 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u93 Z1536 93),Z6837,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2507 113),Z3818⟩,⟨⟨Z606,(R (R Z5627 u39 39) u103 103),Z606,Z606⟩,⟨Z1830,(R (R Z7194 u16 16) u80 80),Z1830,Z1830⟩,(R u63 Z2802 63),Z4491⟩,⟨⟨Z998,Z6180,Z998,Z998⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R Z7463 u16 16) u80 80),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R (R u60 Z3078 60) u64 64),(R Z4980 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5062 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z7495,Z2197,Z2197⟩,Z3320⟩,⟨⟨Z247,(R Z5229 u87 87),Z247,Z247⟩,⟨Z1427,Z6704,Z1427,Z1427⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7769,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3639⟩,⟨⟨Z522,(R Z5441 u86 86),Z522,Z522⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6863,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2550 113),Z3881⟩,⟨⟨(R Z719 u80 80),(R Z5720 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1858,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1858,Z1858⟩,(R u49 Z2895 49),(R (R Z4629 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5100 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,Z6408,Z1343,Z1343⟩,⟨Z2240,Z7594,Z2240,Z2240⟩,Z3434⟩,⟨⟨Z317,Z5275,Z317,Z317⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6780 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7805,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3708⟩,⟨⟨Z555,(R Z5516 u87 87),Z555,Z555⟩,⟨(R Z1760 u106 106),(R (R Z6938 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2603 113),(R Z4147 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5826 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1936,(R (R Z7418 u16 16) u80 80),Z1936,Z1936⟩,(R (R Z2998 u106 106) u124 124),Z4924⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5136,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1369,(R Z6532 u64 64),Z1369,Z1369⟩,⟨Z2273,Z7703,Z2273,Z2273⟩,Z3500⟩,⟨⟨(R u1 Z408 1),(R Z5343 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z6805 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2473,Z3764⟩,⟨⟨Z580,(R Z5575 u87 87),Z580,Z580⟩,⟨Z1818,(R (R Z7068 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2713 113),(R (R (R Z4284 u39 39) u84 84) u103 103)⟩,⟨⟨Z959,Z6020,Z959,Z959⟩,⟨Z1975,(R (R Z7448 u16 16) u80 80),Z1975,Z1975⟩,(R u60 Z3055 60),(R (R (R Z4958 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5194 u84 84) u87 87),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1410,Z6616,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z7735,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3574⟩,⟨⟨Z491,(R Z5380 u84 84),Z491,Z491⟩,⟨(R u29 Z1556 29),Z6841,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨(R Z613 u80 80),(R Z5657 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1834,(R (R Z7199 u16 16) u80 80),Z1834,Z1834⟩,(R u120 Z2868 120),(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨Z1005,(R Z6232 u64 64),Z1005,Z1005⟩,⟨(R u120 (R u72 Z2076 72) 120),(R (R Z7469 u16 16) u80 80),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,Z3158,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u42 Z2150 42),(R (R Z7475 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3207⟩,⟨⟨(R Z167 u8 8),(R Z5206 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1416,Z6644,Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z7743,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3613⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1567 29),Z6849,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2518 113),Z3864⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5672 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1842,Z7248,Z1842,Z1842⟩,(R u120 Z2877 120),(R (R Z4557 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5076 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R Z6342 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2211,Z7520,Z2211,Z2211⟩,Z3339⟩,⟨⟨Z267,Z5242,Z267,Z267⟩,⟨(R u60 Z1432 60),Z6722,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2339 45),(R Z7775 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3647⟩,⟨⟨Z541,(R (R Z5462 u86 86) u96 96),Z541,Z541⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6873 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2555 113),Z3886⟩,⟨⟨(R Z746 u16 16),(R Z5738 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,(R (R Z7398 u16 16) u80 80),Z1866,Z1866⟩,(R u42 Z2952 42),Z4676⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5109 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1349,Z6432,Z1349,Z1349⟩,⟨(R u60 Z2248 60),Z7618,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3456⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5298,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z7831 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3719⟩,⟨⟨Z560,(R (R Z5533 u87 87) u96 96),Z560,Z560⟩,⟨(R Z1786 u39 39),(R Z6970 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2615 113),Z4183⟩,⟨⟨Z883,(R (R Z5972 u16 16) u80 80),Z883,Z883⟩,⟨Z1946,(R (R Z7435 u16 16) u80 80),Z1946,Z1946⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z4937 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5146 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1384,Z6552,Z1384,Z1384⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7711 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3528⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),Z6812,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2484 u80 80),Z3774⟩,⟨⟨(R Z591 u16 16),(R Z5599 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1823,(R Z7094 u64 64),Z1823,Z1823⟩,Z2754,(R (R (R Z4390 u39 39) u87 87) u103 103)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6084,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z7454 u16 16) u80 80),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u60 Z3066 60),(R (R Z4968 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5021 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R (R Z6314 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u42 Z2157 42),(R (R Z7481 u16 16) u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u60 Z1420 60),Z6660,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),Z7748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3617⟩,⟨⟨(R Z511 u106 106),(R (R (R Z5420 u86 86) u87 87) u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z6855 u64 64),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R u49 Z2524 49),Z3874⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5682 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1848,Z7266,Z1848,Z1848⟩,(R u120 (R u88 Z2882 88) 120),(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5082 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1322,Z1322⟩,⟨Z2223,Z7554,Z2223,Z2223⟩,Z3357⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1462 u96 96) u124 124),Z6755,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2363 109),Z7784,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3672⟩,⟨⟨Z545,(R Z5475 u86 86),Z545,Z545⟩,⟨(R u42 Z1723 42),(R (R Z6886 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u49 Z2576 49),Z4088⟩,⟨⟨(R Z772 u80 80),(R (R Z5763 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1870,(R (R Z7407 u16 16) u80 80),Z1870,Z1870⟩,(R u42 Z2965 42),(R Z4907 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5118,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1355,(R Z6448 u64 64),Z1355,Z1355⟩,⟨(R u42 Z2253 42),(R Z7629 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3465⟩,⟨⟨(R u72 Z386 72),(R (R Z5321 u84 84) u86 86),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1492 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7845 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3737⟩,⟨⟨Z567,(R (R Z5540 u87 87) u96 96),Z567,Z567⟩,⟨Z1800,Z6987,Z1800,Z1800⟩,(R u60 Z2637 60),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5992,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1962,(R (R Z7439 u16 16) u80 80),Z1962,Z1962⟩,Z3045,(R (R (R Z4944 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5163,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R Z6568 u64 64),Z1394,Z1394⟩,⟨(R u45 Z2298 45),Z7718,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3540⟩,⟨⟨(R u42 Z466 42),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u29 Z1510 29),Z6831,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2490 49),Z3800⟩,⟨⟨Z600,Z5611,Z600,Z600⟩,⟨Z1827,Z7180,Z1827,Z1827⟩,(R u120 Z2774 120),Z4463⟩,⟨⟨Z992,Z6148,Z992,Z992⟩,⟨(R u72 Z2069 72),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R (R u60 Z3073 60) u64 64),(R Z4974 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5034 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z6322 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u42 Z2161 42),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u42 Z2161 42),(R u42 Z2161 42)⟩,Z3317⟩,⟨⟨(R u65 Z221 65),(R (R Z5224 u87 87) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1424,Z6676,Z1424,Z1424⟩,⟨(R u45 Z2331 45),Z7763,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3632⟩,⟨⟨Z517,(R (R Z5432 u86 86) u96 96),Z517,Z517⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6860,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2529 49),Z3878⟩,⟨⟨(R Z695 u16 16),(R Z5715 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1855,(R (R Z7301 u16 16) u80 80),Z1855,Z1855⟩,(R u120 (R u88 Z2886 88) 120),Z4615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5094 u39 39) u86 86) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1330,Z6368,Z1330,Z1330⟩,⟨Z2237,(R Z7565 u64 64),Z2237,Z2237⟩,Z3424⟩,⟨⟨(R Z298 u86 86),Z5268,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u29 Z1469 29),Z6770,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z7801,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3690⟩,⟨⟨Z550,(R (R (R Z5486 u39 39) u86 86) u103 103),Z550,Z550⟩,⟨Z1750,(R (R Z6933 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2587 49),Z4104⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5794 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1920 u103 103),(R (R Z7415 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2994 u124 124),Z4916⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5130 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1359,Z6516,Z1359,Z1359⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7695,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3491⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5340 u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1498 93),Z6800,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2467,Z3759⟩,⟨⟨Z574,(R (R (R Z5561 u39 39) u87 87) u103 103),Z574,Z574⟩,⟨(R Z1814 u103 103),Z7010,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2660 120),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R Z934 u86 86),Z6008,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1972,(R (R Z7445 u16 16) u80 80),Z1972,Z1972⟩,(R Z3049 u124 124),(R Z4954 u86 86)⟩⟩,⟨⟨⟨Z141,Z5178,Z141,Z141⟩,⟨Z1407,(R Z6600 u64 64),Z1407,Z1407⟩,⟨(R u45 Z2305 45),Z7730,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3564⟩,⟨⟨(R u42 Z478 42),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1553,(R Z6838 u64 64),Z1553,Z1553⟩,(R u113 Z2508 113),Z3823⟩,⟨⟨Z607,(R (R Z5630 u39 39) u103 103),Z607,Z607⟩,⟨Z1831,(R (R Z7195 u16 16) u80 80),Z1831,Z1831⟩,(R u63 Z2805 63),Z4492⟩,⟨⟨Z999,Z6192,Z999,Z999⟩,⟨(R u120 Z2073 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u109 (R u93 Z3141 93) 109),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5067,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1278,(R (R Z6336 u16 16) u80 80),Z1278,Z1278⟩,⟨Z2198,Z7496,Z2198,Z2198⟩,Z3323⟩,⟨⟨Z255,(R Z5230 u87 87),Z255,Z255⟩,⟨(R u60 Z1428 60),(R Z6708 u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z7770,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3641⟩,⟨⟨Z531,(R Z5448 u86 86),Z531,Z531⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6868 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2551 113),Z3882⟩,⟨⟨(R Z720 u80 80),(R Z5723 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1859,Z7323,Z1859,Z1859⟩,(R u113 Z2921 113),(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5103 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1344,Z6412,Z1344,Z1344⟩,⟨Z2241,Z7603,Z2241,Z2241⟩,Z3437⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5280,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z7806,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3710⟩,⟨⟨Z556,(R (R Z5521 u87 87) u96 96),Z556,Z556⟩,⟨Z1761,(R (R Z6940 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2604 113),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5830 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,(R (R Z7419 u16 16) u80 80),Z1937,Z1937⟩,Z2999,(R Z4926 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5139 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1376,Z6536,Z1376,Z1376⟩,⟨Z2275,Z7705,Z2275,Z2275⟩,Z3501⟩,⟨⟨(R u1 Z420 1),(R Z5346 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1502 29),Z6807,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2475,Z3765⟩,⟨⟨Z581,(R Z5579 u87 87),Z581,Z581⟩,⟨Z1819,(R (R Z7069 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2726 113),(R Z4289 u84 84)⟩,⟨⟨Z960,Z6024,Z960,Z960⟩,⟨Z1976,(R (R Z7450 u16 16) u80 80),Z1976,Z1976⟩,(R u60 Z3056 60),(R Z4960 u86 86)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5195 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1411,Z6620,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z7738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3575⟩,⟨⟨Z496,(R (R (R Z5382 u39 39) u84 84) u103 103),Z496,Z496⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6842,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2513 113),Z3858⟩,⟨⟨(R Z614 u80 80),(R Z5658 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1835,(R (R Z7200 u16 16) u80 80),Z1835,Z1835⟩,(R u120 (R u88 Z2870 88) 120),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨Z1009,(R (R Z6236 u16 16) u80 80),Z1009,Z1009⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7471 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R (R Z3181 u61 61) u64 64),(R Z4991 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5006 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z6308 u16 16) u80 80),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u42 Z2151 42),(R (R Z7476 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3208⟩,⟨⟨(R u72 Z172 72),(R Z5209 u86 86),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u60 Z1417 60),Z6648,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),Z7745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3614⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5392 u39 39) u84 84) u103 103),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6850,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2521 113),Z3866⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5674,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1845,Z7249,Z1845,Z1845⟩,(R u120 (R u88 Z2879 88) 120),(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5077 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1315,(R (R Z6344 u16 16) u80 80),Z1315,Z1315⟩,⟨Z2212,(R Z7521 u64 64),Z2212,Z2212⟩,Z3341⟩,⟨⟨(R u72 Z275 72),Z5253,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u60 Z1433 60),Z6725,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z7776,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3649⟩,⟨⟨Z542,(R (R (R Z5465 u39 39) u86 86) u103 103),Z542,Z542⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6877 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113),Z4051⟩,⟨⟨(R Z747 u16 16),(R (R Z5753 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,(R (R Z7400 u16 16) u80 80),Z1867,Z1867⟩,(R u60 (R u42 Z2958 42) 60),Z4687⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5110 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1351,Z6436,Z1351,Z1351⟩,⟨Z2249,Z7620,Z2249,Z2249⟩,Z3458⟩,⟨⟨(R u72 Z380 72),Z5301,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z7832 u64 64),Z2435,Z2435⟩,Z3722⟩,⟨⟨Z562,(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),Z562,Z562⟩,⟨(R Z1787 u39 39),Z6982,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2616 113),Z4184⟩,⟨⟨Z894,Z5976,Z894,Z894⟩,⟨Z1951,(R (R Z7436 u16 16) u80 80),Z1951,Z1951⟩,(R u60 Z3009 60),(R Z4939 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5149 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1385,Z6556,Z1385,Z1385⟩,⟨(R (R Z2292 u106 106) u124 124),Z7712,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3530⟩,⟨⟨Z455,(R Z5357 u84 84),Z455,Z455⟩,⟨(R u29 Z1507 29),Z6813,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2485 u80 80),Z3793⟩,⟨⟨Z593,(R (R (R Z5600 u39 39) u96 96) u103 103),Z593,Z593⟩,⟨Z1824,Z7134,Z1824,Z1824⟩,(R Z2755 u56 56),(R Z4401 u87 87)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6100 u64 64),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z7455 u16 16) u80 80),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u60 Z3067 60),(R Z4970 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5023,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R (R Z6316 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u42 Z2158 42),(R (R Z7484 u16 16) u80 80),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z185 72),(R Z5216 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1421,Z6664,Z1421,Z1421⟩,⟨(R u109 Z2328 109),(R Z7753 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3618⟩,⟨⟨Z512,(R (R Z5425 u86 86) u87 87),Z512,Z512⟩,⟨(R (R Z1627 u16 16) u24 24),Z6856,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2525 49),Z3875⟩,⟨⟨Z671,(R (R Z5685 u39 39) u103 103),Z671,Z671⟩,⟨Z1849,(R (R Z7296 u16 16) u80 80),Z1849,Z1849⟩,(R u120 Z2883 120),(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5086 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,Z6352,Z1323,Z1323⟩,⟨Z2224,Z7557,Z2224,Z2224⟩,Z3359⟩,⟨⟨(R u72 Z286 72),(R Z5262 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6756,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2364 109),Z7785,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3674⟩,⟨⟨Z546,(R Z5479 u86 86),Z546,Z546⟩,⟨(R u42 Z1729 42),(R Z6900 u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u49 Z2578 49),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨(R Z773 u80 80),(R (R Z5766 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1871,(R (R Z7409 u16 16) u80 80),Z1871,Z1871⟩,Z2979,Z4908⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5119 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1356,Z6496,Z1356,Z1356⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7689,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3467⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5325 u84 84) u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2460 u16 16) u64 64),Z3741⟩,⟨⟨Z568,(R (R (R Z5551 u39 39) u87 87) u103 103),Z568,Z568⟩,⟨Z1801,Z6990,Z1801,Z1801⟩,(R u60 Z2643 60),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5996,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1963,(R (R Z7442 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z3046 u124 124) u127 127),(R Z4947 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5166 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,Z6572,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z7720,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3559⟩,⟨⟨Z471,(R (R Z5367 u84 84) u96 96),Z471,Z471⟩,⟨(R u93 Z1532 93),Z6833,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2505 49),Z3811⟩,⟨⟨Z601,(R (R Z5617 u39 39) u103 103),Z601,Z601⟩,⟨Z1828,(R (R Z7191 u16 16) u80 80),Z1828,Z1828⟩,(R Z2785 u86 86),Z4464⟩,⟨⟨Z993,Z6152,Z993,Z993⟩,⟨(R u120 Z2070 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R u60 Z3075 60) u64 64),(R Z4977 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5058 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),(R (R Z6324 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u42 Z2162 42),Z7490,(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z3318⟩,⟨⟨(R u65 Z227 65),(R Z5226 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1425,Z6680,Z1425,Z1425⟩,⟨(R u45 Z2332 45),(R Z7767 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3633⟩,⟨⟨Z518,(R (R (R Z5435 u39 39) u86 86) u103 103),Z518,Z518⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6861,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2531 49),Z3879⟩,⟨⟨Z696,(R (R (R Z5717 u39 39) u96 96) u103 103),Z696,Z696⟩,⟨Z1856,(R (R Z7302 u16 16) u80 80),Z1856,Z1856⟩,(R u120 Z2887 120),(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5096 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1333,Z6388,Z1333,Z1333⟩,⟨Z2238,Z7582,Z2238,Z2238⟩,Z3427⟩,⟨⟨Z300,(R (R Z5269 u39 39) u103 103),Z300,Z300⟩,⟨(R u29 Z1473 29),Z6771,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7802 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3691⟩,⟨⟨Z551,(R Z5497 u86 86),Z551,Z551⟩,⟨Z1751,(R (R Z6936 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2588 49),Z4115⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1924,(R (R Z7416 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z2995 u106 106) u124 124),(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5132,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1360,Z6524,Z1360,Z1360⟩,⟨(R u60 Z2261 60),(R Z7696 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3495⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5341 u84 84) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1499 93),Z6801,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2469,Z3762⟩,⟨⟨Z575,(R (R (R Z5564 u39 39) u87 87) u103 103),Z575,Z575⟩,⟨Z1815,(R Z7033 u64 64),Z1815,Z1815⟩,(R (R Z2678 u84 84) u124 124),(R Z4275 u84 84)⟩,⟨⟨Z936,Z6012,Z936,Z936⟩,⟨Z1973,(R (R Z7446 u16 16) u80 80),Z1973,Z1973⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4955 u86 86) u96 96)⟩⟩,⟨⟨⟨Z150,Z5181,Z150,Z150⟩,⟨Z1408,Z6604,Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z7733,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3566⟩,⟨⟨Z486,(R Z5376 u84 84),Z486,Z486⟩,⟨(R u29 Z1554 29),Z6839,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2509 113),Z3825⟩,⟨⟨Z611,(R Z5654 u96 96),Z611,Z611⟩,⟨Z1832,(R (R Z7196 u16 16) u80 80),Z1832,Z1832⟩,(R (R Z2810 u39 39) u56 56),Z4493⟩,⟨⟨Z1003,Z6216,Z1003,Z1003⟩,⟨(R u72 Z2074 72),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4983 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5068,Z35,Z35⟩,⟨(R u93 Z1281 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,Z7498,Z2199,Z2199⟩,Z3325⟩,⟨⟨Z256,(R Z5233 u87 87),Z256,Z256⟩,⟨(R u60 Z1429 60),(R Z6712 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7771,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3642⟩,⟨⟨Z533,(R Z5449 u86 86),Z533,Z533⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6869,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2552 113),Z3883⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5726 u39 39) u96 96) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1860,Z7345,Z1860,Z1860⟩,(R u113 Z2933 113),(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5104 u87 87) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1345,Z6420,Z1345,Z1345⟩,⟨Z2242,Z7606,Z2242,Z2242⟩,Z3451⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5286 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1485 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7820,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3713⟩,⟨⟨Z557,(R (R (R Z5524 u39 39) u87 87) u103 103),Z557,Z557⟩,⟨(R Z1762 u106 106),(R (R Z6941 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2605 113),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5956,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,(R (R Z7421 u16 16) u80 80),Z1940,Z1940⟩,(R u63 (R u60 Z3000 60) 63),Z4927⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z6540,Z1380,Z1380⟩,⟨Z2277,Z7706,Z2277,Z2277⟩,Z3505⟩,⟨⟨(R u65 Z434 65),(R Z5350 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),Z6809,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2478,Z3767⟩,⟨⟨Z585,(R Z5587 u96 96),Z585,Z585⟩,⟨Z1820,(R (R Z7076 u16 16) u80 80),Z1820,Z1820⟩,Z2734,(R (R Z4327 u86 86) u96 96)⟩,⟨⟨Z962,(R Z6028 u64 64),Z962,Z962⟩,⟨Z2030,(R (R Z7451 u16 16) u80 80),Z2030,Z2030⟩,(R u60 Z3060 60),(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5197 u84 84) u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1412,Z6624,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z7740 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3578⟩,⟨⟨Z497,(R Z5384 u84 84),Z497,Z497⟩,⟨(R u29 Z1564 29),Z6845,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2514 113),Z3859⟩,⟨⟨(R Z616 u80 80),Z5663,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1836,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1836,Z1836⟩,(R u120 (R u88 Z2873 88) 120),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩,⟨⟨(R Z1010 u24 24),Z6256,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u45 Z2095 45),(R (R Z7472 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R Z3182 u61 61) u64 64),(R (R Z4994 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5007 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z6310 u16 16) u80 80),Z1101,Z1101⟩,⟨(R u42 Z2152 42),(R (R Z7477 u16 16) u80 80),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3209⟩,⟨⟨(R u72 Z174 72),(R (R Z5211 u86 86) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1418,(R Z6652 u64 64),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z7746,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5395 u39 39) u84 84) u103 103),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6851,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2522,Z3868⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5675,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1846,Z7251,Z1846,Z1846⟩,(R u120 Z2880 120),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5079 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1316,Z1316⟩,⟨Z2217,Z7546,Z2217,Z2217⟩,Z3351⟩,⟨⟨(R u72 Z277 72),(R Z5258 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1442,(R (R Z6749 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 Z2358 109),Z7779,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3651⟩,⟨⟨Z543,(R Z5471 u86 86),Z543,Z543⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6880 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113),(R Z4077 u96 96)⟩,⟨⟨(R Z748 u16 16),Z5759,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1868,(R (R Z7403 u16 16) u80 80),Z1868,Z1868⟩,(R u60 Z2959 60),Z4904⟩⟩,⟨⟨⟨Z87,(R Z5113 u87 87),Z87,Z87⟩,⟨Z1353,Z6440,Z1353,Z1353⟩,⟨(R u60 Z2250 60),(R Z7622 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3460⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z5313 u84 84) u86 86) u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1490 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),Z7833,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3733⟩,⟨⟨Z564,(R (R Z5536 u87 87) u96 96),Z564,Z564⟩,⟨(R Z1788 u39 39),Z6984,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2617 113),Z4208⟩,⟨⟨Z906,Z5980,Z906,Z906⟩,⟨Z1960,(R (R Z7437 u16 16) u80 80),Z1960,Z1960⟩,(R u63 Z3011 63),(R (R Z4941 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5157 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,Z6560,Z1388,Z1388⟩,⟨(R (R Z2294 u106 106) u124 124),Z7715,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3531⟩,⟨⟨Z459,(R (R Z5363 u84 84) u96 96),Z459,Z459⟩,⟨(R u29 Z1508 29),Z6815,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2486 u80 80),Z3794⟩,⟨⟨Z595,(R Z5606 u96 96),Z595,Z595⟩,⟨Z1825,Z7158,Z1825,Z1825⟩,(R Z2757 u56 56),Z4431⟩,⟨⟨(R Z986 u84 84),Z6132,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z7458 u16 16) u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u60 Z3068 60),(R (R (R Z4971 u39 39) u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5030 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),(R (R Z6318 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u42 Z2159 42),(R (R Z7486 u16 16) u80 80),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z191 u84 84),(R Z5217 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u60 Z1422 60),Z6668,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2329,Z7756,Z2329,Z2329⟩,Z3619⟩,⟨⟨Z513,(R (R Z5426 u86 86) u87 87),Z513,Z513⟩,⟨(R (R Z1628 u24 24) u64 64),Z6857,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2526 49),Z3876⟩,⟨⟨(R Z692 u16 16),Z5693,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1853,(R (R Z7298 u16 16) u80 80),Z1853,Z1853⟩,(R u120 (R u88 Z2884 88) 120),Z4599⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5088 u86 86) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,Z6360,Z1327,Z1327⟩,⟨Z2225,(R Z7560 u64 64),Z2225,Z2225⟩,Z3385⟩,⟨⟨(R u72 Z288 72),(R Z5263 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z6758,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2365 109),Z7797,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3675⟩,⟨⟨Z547,(R (R (R Z5482 u39 39) u86 86) u103 103),Z547,Z547⟩,⟨(R u42 Z1730 42),Z6924,(R u42 Z1730 42),(R u42 Z1730 42)⟩,(R u49 Z2579 49),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R Z774 u80 80),(R (R Z5790 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1905 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2990,(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5125,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1357,Z6504,Z1357,Z1357⟩,⟨(R u42 Z2255 42),Z7691,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3488⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5334 u84 84) u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1495 93),Z6795,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2461 u16 16) u64 64),Z3756⟩,⟨⟨Z569,(R Z5554 u87 87),Z569,Z569⟩,⟨(R Z1812 u103 103),(R Z6991 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u60 Z2648 60),Z4231⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6000,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1969,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1969,Z1969⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4952 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5167 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1400,Z6576,Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z7721,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3561⟩,⟨⟨(R u42 Z472 42),(R (R Z5368 u84 84) u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u93 Z1533 93),Z6834,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z605,(R (R Z5626 u39 39) u103 103),Z605,Z605⟩,⟨Z1829,(R (R Z7192 u16 16) u80 80),Z1829,Z1829⟩,Z2787,(R (R Z4484 u39 39) u103 103)⟩,⟨⟨Z997,(R (R Z6176 u16 16) u80 80),Z997,Z997⟩,⟨(R u72 Z2071 72),(R (R Z7462 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R u60 Z3077 60) u64 64),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5059 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R (R Z6328 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2189,Z7494,Z2189,Z2189⟩,Z3319⟩,⟨⟨Z244,(R (R (R Z5227 u39 39) u87 87) u103 103),Z244,Z244⟩,⟨(R u60 Z1426 60),Z6692,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),(R Z7768 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3635⟩,⟨⟨Z519,(R Z5438 u86 86),Z519,Z519⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6862 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3880⟩,⟨⟨(R Z718 u80 80),(R Z5719 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1857,(R (R Z7305 u16 16) u80 80),Z1857,Z1857⟩,Z2893,(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5097 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1342,Z6392,Z1342,Z1342⟩,⟨Z2239,(R Z7587 u64 64),Z2239,Z2239⟩,Z3433⟩,⟨⟨Z314,Z5271,Z314,Z314⟩,⟨(R u29 Z1477 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z7803,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3707⟩,⟨⟨Z554,(R (R (R Z5513 u39 39) u87 87) u103 103),Z554,Z554⟩,⟨(R Z1759 u106 106),(R (R Z6937 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2591 49),(R Z4131 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5823 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1925,(R (R Z7417 u16 16) u80 80),Z1925,Z1925⟩,(R (R Z2996 u106 106) u124 124),(R Z4923 u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5133,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1368,Z6528,Z1368,Z1368⟩,⟨(R u60 Z2262 60),Z7697,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3498⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5342 u84 84),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1500,Z6803,Z1500,Z1500⟩,Z2472,Z3763⟩,⟨⟨Z579,(R Z5572 u87 87),Z579,Z579⟩,⟨(R Z1817 u103 103),(R (R Z7053 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2682 49),(R (R (R Z4282 u39 39) u84 84) u103 103)⟩,⟨⟨Z941,Z6016,Z941,Z941⟩,⟨Z1974,(R (R Z7447 u16 16) u80 80),Z1974,Z1974⟩,(R u60 Z3054 60),(R Z4957 u86 86)⟩⟩,⟨⟨⟨Z161,(R (R Z5193 u84 84) u86 86),Z161,Z161⟩,⟨Z1409,Z6608,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z7734,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3572⟩,⟨⟨Z488,(R Z5377 u84 84),Z488,Z488⟩,⟨(R u29 Z1555 29),Z6840,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5655 u39 39) u96 96) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1833,(R (R Z7197 u16 16) u80 80),Z1833,Z1833⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),Z4507⟩,⟨⟨Z1004,Z6224,Z1004,Z1004⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z7468 u16 16) u80 80),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R u109 (R u93 Z3151 93) 109),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5074 u84 84) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z7500 u64 64),Z2209,Z2209⟩,Z3333⟩,⟨⟨Z264,(R Z5236 u96 96),Z264,Z264⟩,⟨Z1430,(R (R Z6716 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u45 Z2337 45),Z7773,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3644⟩,⟨⟨Z536,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),Z536,Z536⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6871,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2553 113),Z3884⟩,⟨⟨Z722,(R (R (R Z5727 u39 39) u96 96) u103 103),Z722,Z722⟩,⟨Z1862,Z7372,Z1862,Z1862⟩,Z2946,(R (R Z4643 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5106 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1347,Z6424,Z1347,Z1347⟩,⟨(R u42 Z2243 42),Z7609,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3452⟩,⟨⟨(R u72 Z328 72),(R (R Z5287 u39 39) u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1486 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z7821,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3715⟩,⟨⟨Z558,(R Z5526 u87 87),Z558,Z558⟩,⟨(R Z1763 u106 106),(R (R Z6942 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2613 113),Z4167⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1943,Z1943⟩,(R u63 (R u60 Z3004 60) 63),(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5142 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,Z6544,Z1382,Z1382⟩,⟨Z2286,Z7707,Z2286,Z2286⟩,Z3506⟩,⟨⟨(R u65 Z440 65),(R (R Z5352 u84 84) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),Z6810,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2482,Z3771⟩,⟨⟨(R Z588 u16 16),(R (R Z5590 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1821,(R (R Z7080 u16 16) u80 80),Z1821,Z1821⟩,Z2744,(R (R (R Z4338 u39 39) u86 86) u103 103)⟩,⟨⟨Z982,(R (R Z6044 u16 16) u80 80),Z982,Z982⟩,⟨Z2041,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2041,Z2041⟩,(R u60 Z3061 60),(R Z4964 u86 86)⟩⟩,⟨⟨⟨Z165,(R Z5198 u84 84),Z165,Z165⟩,⟨Z1413,Z6636,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z7741,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3589⟩,⟨⟨Z499,(R Z5385 u84 84),Z499,Z499⟩,⟨(R u29 Z1565 29),(R Z6847 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2515 113),Z3860⟩,⟨⟨(R Z617 u80 80),(R (R Z5664 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1837,Z7240,Z1837,Z1837⟩,(R u120 (R u88 Z2875 88) 120),(R Z4531 u96 96)⟩,⟨⟨(R Z1014 u24 24),Z6264,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3183 u61 61),Z4997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20377 ok20377)
